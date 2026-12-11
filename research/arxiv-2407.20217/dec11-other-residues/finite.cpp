// Exact integer branch-and-bound over multisets of chain lengths on the thirteen competing cubic kernels.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using Word=std::int64_t;
using Data=std::vector<Word>;
struct Big {
    std::vector<std::uint32_t> limb{1};
    void times(Word a) {
        assert(a>=0);
        unsigned __int128 carry=0;
        for (auto &v:limb) {
            auto next=static_cast<unsigned __int128>(v)*static_cast<std::uint64_t>(a)+carry;
            v=static_cast<std::uint32_t>(next); carry=next>>32;
        }
        while (carry) { limb.push_back(static_cast<std::uint32_t>(carry)); carry>>=32; }
        while (limb.size()>1 && !limb.back()) limb.pop_back();
    }
    bool operator<=(const Big &other) const {
        if (limb.size()!=other.limb.size()) return limb.size()<other.limb.size();
        return !std::lexicographical_compare(other.limb.rbegin(),other.limb.rend(),limb.rbegin(),limb.rend());
    }
};

Word power(Word x,int n) {
    Word out=1;
    while (n--) out*=x;
    return out;
}

struct Search {
    int k,q,r;
    Word target;
    std::array<int,15> x{};
    std::uint64_t nodes=0, cuts=0;
    Data start;
    Search(int d,int base,int remainder,Word ref,const std::vector<std::pair<int,int>>& edges):k(d),q(base),r(remainder),target(ref),start(1<<15) {
        for (int mask=0;mask<(1<<15);mask++) {
            if (__builtin_popcount(unsigned(mask))!=k) continue;
            int seen=1,old=0;
            while (seen!=old) {
                old=seen;
                for (int j=0;j<15;j++) if (!(mask>>j&1)) {
                    int two=(1<<edges[j].first)|(1<<edges[j].second);
                    if (seen&two) seen|=two;
                }
            }
            start[mask]=(seen==1023);
        }
    }
    Data fixed(const Data& h,int value) {
        std::size_t n=h.size()/2;
        Data g(n);
        for (std::size_t m=0;m<n;m++) g[m]=h[m]+value*h[n+m];
        return g;
    }
    bool bound(const Data& h,int n,int left,int lo,int hi) {
        if (n==0) return h[0]<=target;
        // At the conditional barycenter the n free coordinates have value left/n.
        // value = n^k F, and deriv[j] = n^(k-1) partial_j F.
        Word value=0,deriv[15]={},vp[7]={},dp[7]={};
        for (int d=0;d<=k;d++) {
            vp[d]=power(left,d)*power(n,k-d);
            if (d) dp[d]=power(left,d-1)*power(n,k-d);
        }
        for (unsigned m=0;m<h.size();m++) if (h[m]) {
            unsigned d=__builtin_popcount(m);
            value+=h[m]*vp[d];
            for (unsigned s=m;s;s=s&(s-1))
                deriv[__builtin_ctz(s)]+=h[m]*dp[d];
        }
        if (value==0) return left==0 || h[0]==0;   // all monomials vanish on this slice
        std::sort(deriv,deriv+n,std::greater<Word>());
        Word w=k*value;
        int avail=left-n*lo;
        for (int j=0;j<n;j++) {
            int extra=std::min(avail,hi-lo);
            w+=deriv[j]*(n*(lo+extra)-left);
            avail-=extra;
        }
        assert(!avail && w>=0);
        const auto upper=static_cast<long double>(w)/(k*value);
        const auto ratio=std::pow(upper,k)*value/(target*static_cast<long double>(power(n,k)));
        if (ratio>1.000001L) return false; // an optional fast rejection of this supporting point
        Big lhs,rhs;
        for(int i=0;i<k;i++) lhs.times(w);
        for(int i=1;i<k;i++) rhs.times(value);
        rhs.times(power(k,k)); rhs.times(target); rhs.times(power(n,k));
        return lhs<=rhs;
    }
    bool visit(const Data& h,int n,int left,int lo,int hi) {
        nodes++;
        if (bound(h,n,left,lo,hi)) { cuts++; return true; }
        if (!n) {
            std::cerr<<"EXCEEDS "<<h[0]<<" > "<<target<<" lengths";
            for (auto v:x) std::cerr<<" "<<v;
            std::cerr<<"\n"; return false;
        }
        int low=std::max(lo,left-(n-1)*hi), high=std::min(hi,left-(n-1)*lo);
        for (int a=low;a<=high;a++) {
            x[n-1]=a;
            if (!visit(fixed(h,a),n-1,left-a,lo,hi)) return false;
        }
        return true;
    }
    bool verify_extremes(int owner) {
        // Relabel one candidate extreme coordinate as the last variable.
        const unsigned a=1u<<owner, b=1u<<14;
        if (a!=b) for (unsigned mask=0;mask<start.size();mask++)
            if ((mask&a) && !(mask&b)) std::swap(start[mask],start[mask^a^b]);
        int m=15*q+r;
        for (int t=q+2;t<=m;t++) {
            x[14]=t;
            if (!visit(fixed(start,t),14,m-t,0,t)) return false;
        }
        for (int t=0;t<q;t++) {
            if (m-t>14*(q+1)) continue;
            x[14]=t;
            if (!visit(fixed(start,t),14,m-t,t,q+1)) return false;
        }
        if (a!=b) for (unsigned mask=0;mask<start.size();mask++)
            if ((mask&a) && !(mask&b)) std::swap(start[mask],start[mask^a^b]);
        return true;
    }
    bool verify_balanced() const {
        // Weighted subset transform: v[S] is F(q*1+1_S). The two possible
        // substitutions are q and q+1 for every coordinate independently.
        Data v=start;
        for (int i=0;i<15;i++) {
            unsigned bit=1u<<i;
            for (unsigned mask=0;mask<v.size();mask++) if (!(mask&bit)) {
                Word a=v[mask], b=v[mask|bit];
                v[mask]=a+q*b;
                v[mask|bit]=a+(q+1)*b;
            }
        }
        for (unsigned mask=0;mask<v.size();mask++)
            if (__builtin_popcount(mask)==r && v[mask]>target) return false;
        return true;
    }
};

int main() {
    int kernel,k,q,r; Word target;
    while (std::cin>>kernel>>k>>q>>r>>target) {
        if (k<4 || k>6 || q<1 || q>7 || r<2 || r>13 || target<1) return 2;
        std::vector<std::pair<int,int>> edges;
        for(int i=0;i<15;i++){int u,v;std::cin>>u>>v;edges.emplace_back(u,v);}
        // Upper bound for absolute intermediate weighted sums and their derivatives,
        // from F<=m^k and sum(x_i partial_i F)=kF on the nonnegative simplex.
        __int128 cap=1;
        for (int i=0;i<k;i++) cap*=(15*(15*q+r));
        assert((4*k+4)*cap<((__int128)1<<63));
        Search search(k,q,r,target,edges);
        bool ok=search.verify_balanced();
        int n;std::cin>>n;
        for(int j=0;j<n;j++){
            int owner;std::cin>>owner;
            if(ok) ok=search.verify_extremes(owner);
        }
        std::cout<<kernel<<" "<<k<<" "<<q<<" "<<r<<" "<<target<<" "<<ok<<" "<<search.nodes<<" "<<search.cuts<<std::endl;
        if(!ok)return 1;
    }
}
