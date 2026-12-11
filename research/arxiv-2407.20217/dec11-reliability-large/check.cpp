// Count small cographic independent sets. Takes nauty multig -G on stdin.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>

using Profile = std::array<unsigned,7>;
using Edge = std::pair<int,int>;
constexpr unsigned N=11, M=16;

struct Forest {
    int p[N];
    Forest(){for(unsigned i=0;i<N;++i)p[i]=i;}
    int find(int i){while(i!=p[i]){p[i]=p[p[i]];i=p[i];}return i;}
    bool join(int a,int b){a=find(a);b=find(b);if(a==b)return false;p[a]=b;return true;}
};

long long trees(int n,const std::vector<Edge>& edges){
    long long a[N][N]{},prev=1;
    for(auto [u,v]:edges) {++a[u][u];++a[v][v];--a[u][v];--a[v][u];}
    for(int k=0;k<n-2;++k){
        long long pivot=a[k][k];
        assert(pivot>0);
        for(int i=k+1;i<n-1;++i) for(int j=k+1;j<n-1;++j)
            a[i][j]=(a[i][j]*pivot-a[i][k]*a[k][j])/prev;
        prev=pivot;
    }
    return a[n-2][n-2];
}

struct Cographic {
    unsigned col[M]{}, edge_with[64]{}, span[64]{};
    Profile counts{};
    void independent(int d,unsigned eligible,unsigned forbidden) {
        ++counts[d];
        eligible &= ~forbidden;
        if(d==5){counts[6]+=std::popcount(eligible);return;}
        while(eligible){
            unsigned k=std::countr_zero(eligible);
            eligible&=eligible-1;
            unsigned next=forbidden;
            for(int j=0;j<(1<<d);++j){
                unsigned x=span[j]^col[k];
                span[(1<<d)+j]=x;
                next|=edge_with[x];
            }
            independent(d+1,eligible,next);
        }
    }
    Profile count(int n,const std::vector<Edge>& e){
        const int m=e.size();
        assert(m==n+5 && m<=int(M));
        Forest forest;
        unsigned cuts[N]{},up[N]{},dep[N]{};
        bool chords[M]{};
        for(int i=0;i<m;++i){
            auto [u,v]=e[i];
            if(forest.join(u,v)){cuts[u]|=1u<<i;cuts[v]|=1u<<i;}
            else chords[i]=true;
        }
        unsigned visited=1,bfs[N]{};
        int head=0,tail=1;
        while(head<tail){
            unsigned v=bfs[head++];
            for(unsigned bits=cuts[v];bits;bits&=bits-1){
                unsigned i=std::countr_zero(bits);
                unsigned w=e[i].first^e[i].second^v;
                if(visited&(1u<<w))continue;
                visited|=1u<<w;bfs[tail++]=w;up[w]=i;dep[w]=dep[v]+1;
            }
        }
        assert(tail==n);
        int coord=0;
        for(int i=0;i<m;++i)if(chords[i]){
            unsigned bit=1u<<coord++;
            col[i]=bit;
            auto [u,v]=e[i];
            while(u!=v){
                if(dep[u]<dep[v])std::swap(u,v);
                unsigned j=up[u];
                col[j]|=bit;
                u=e[j].first^e[j].second^u;
            }
        }
        assert(coord==6);
        for(int i=0;i<m;++i)edge_with[col[i]]|=1u<<i;
        independent(0,(1u<<m)-1,edge_with[0]);
        return counts;
    }
};

struct CutChecker {
    // For each physical link-cut mask c, lists all failure masks having
    // at most five bits and containing c.
    std::array<std::vector<std::uint16_t>,1<<M> supersets;
    std::array<std::uint32_t,1<<M> seen{};
    std::array<unsigned char,1<<M> sizes{};
    unsigned words[6]{}, stamp=0;
    explicit CutChecker(int m){
        for(unsigned failed=0;failed<(1u<<m);++failed){
            unsigned size=std::popcount(failed);
            sizes[failed]=size;
            if(size>5)continue;
            ++words[size];
            for(unsigned c=failed;c;c=(c-1)&failed)
                supersets[c].push_back(static_cast<std::uint16_t>(failed));
        }
    }
    Profile count(int n,const std::vector<Edge>& e){
        ++stamp;
        assert(stamp);
        unsigned incident[N]{},cut=0;
        for(unsigned i=0;i<e.size();++i){
            incident[e[i].first]|=1u<<i;
            incident[e[i].second]|=1u<<i;
        }
        Profile p{};
        std::copy(words,words+6,p.begin());
        // A Gray traversal of all vertex sets omitting vertex n-1
        // examines each nontrivial bipartition exactly once.
        for(unsigned i=1;i<(1u<<(n-1));++i){
            cut^=incident[std::countr_zero(i)];
            assert(cut); // input is connected
            for(unsigned failed:supersets[cut])if(seen[failed]!=stamp){
                seen[failed]=stamp;
                --p[sizes[failed]];
            }
        }
        p[6]=trees(n,e);
        return p;
    }
};

Profile direct(int n,const std::vector<Edge>& edges){
    Profile p{};
    const unsigned m=edges.size();
    for(unsigned mask=0;mask<(1u<<m);++mask){
        int d=std::popcount(mask);
        if(d>6)continue;
        Forest f;
        int used=0;
        for(unsigned i=0;i<m;++i)if(!(mask&(1u<<i)))used+=f.join(edges[i].first,edges[i].second);
        p[d]+=(used==n-1);
    }
    return p;
}

bool read(std::istream& in,int& n,long long& aut,std::vector<Edge>& e){
    int pairs;
    if(!(in>>n>>pairs>>aut))return false;
    e.clear();
    for(int i=0;i<pairs;++i){
        int u,v,w;
        if(!(in>>u>>v>>w) || u<0 || v>=n || u>=v || w<1)std::abort();
        for(int j=0;j<w;++j)e.emplace_back(u,v);
    }
    return true;
}

int main(int argc,char**argv){
    if(argc!=2)return 2;
    std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
    std::ifstream reference(argv[1]);
    int n=0;
    long long aut=0;
    std::vector<Edge> e;
    if(!read(reference,n,aut,e))return 3;
    const int order=n;
    long long factorial=1;
    for(int i=1;i<=n;++i)factorial*=i;
    Profile target=direct(n,e);
    assert(target==Cographic{}.count(n,e));
    static CutChecker cuts(e.size());
    long long count=0,labels=0,ties=0,tie_labels=0,violations=0;
    while(read(std::cin,n,aut,e)){
        assert(n==order && factorial%aut==0);
        auto v=Cographic{}.count(n,e);
        assert(cuts.count(n,e)==v);
        if(count%40009==0 || v==target)assert(direct(n,e)==v);
        ++count;labels+=factorial/aut;
        bool excess=false;
        for(unsigned d=0;d<=6;++d)excess|=v[d]>target[d];
        if(excess){
            if(++violations<=5){std::cerr<<"incomparable: ";for(auto x:v)std::cerr<<x<<" ";std::cerr<<"\n";}
        }
        if(v==target){++ties;tie_labels+=factorial/aut;}
    }
    std::cout<<"n="<<n<<" m="<<n+5<<" biconnected_classes="<<count
             <<" labelled="<<labels<<" target_equal="<<ties<<" labelled_equal="<<tie_labels
             <<" exceeds_in_one_or_more_coefficients="<<violations<<"\nretained counts:";
    for(auto it=target.rbegin();it!=target.rend();++it)std::cout<<" "<<*it;
    std::cout<<'\n';
    return count && ties==1 && !violations ? 0:1;
}
