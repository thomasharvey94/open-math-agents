// Independent arithmetic replay for the finite part of the assignment problem.
// g++ -O3 -std=c++17 -fopenmp disk_exact.cpp -lgmpxx -lgmp -o disk_exact
#include <gmpxx.h>
#include <algorithm>
#include <chrono>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
#include <omp.h>
using Z=mpz_class;
using Vec=std::vector<Z>;
static void must(bool ok) { if(!ok) {std::cerr<<"Verification failed\n";std::abort();} }

// Evaluate Q(t)=F(-t) D(-t) over integers. D is the product of all off-diagonal denominators.
// A rectangular prefix in the recurrence contributes each factor exactly once.
static Z point(int k,int m,int n,long t) {
    Vec prev(k+1),cur(k+1),col(k,Z(1));
    prev[0]=1;
    Z row, left, sum;
    for (int i=1;i<=k;i++) {
        long d=n-k+i; row=1;
        for (int j=0;j<i;j++) {
            long a=m-j;
            sum=prev[j]*row*d;
            if (j) {
                left=prev[j-1]*row*d-cur[j-1]*((i-j+1)*t);
                sum+=left*col[j]*a;
            }
            cur[j]=sum;
            long den=a*d+(i-j)*t;
            row*=den;
            col[j]*=den;
        }
        must(mpz_divisible_ui_p(cur[i-1].get_mpz_t(),d));
        cur[i]=prev[i-1]*row-(cur[i-1]/d)*t;
        cur.swap(prev);
    }
    return prev[k];
}

// Degree at most k(k+1)/2. Forward differences in the falling factorial basis.
static Vec polynomial(int k,int m,int n) {
    int e=k*(k+1)/2;
    Vec a(e+1),p(e+1);
    for(int i=0;i<=e;i++) a[i]=point(k,m,n,i);
    Z fact=1;
    for(int j=1;j<=e;j++) {
        fact*=j;
        for(int i=e;i>=j;i--) a[i]-=a[i-1];
        must(mpz_divisible_p(a[j].get_mpz_t(),fact.get_mpz_t()));
        mpz_divexact(p[j].get_mpz_t(),a[j].get_mpz_t(),fact.get_mpz_t());
    }
    p[0]=a[0];
    for(int j=e-1;j>=0;j--)
        for(int i=j;i<e;i++) p[i]-=p[i+1]*j;
    while(!p.empty() && p.back()==0) p.pop_back();
    must(int(p.size())==e-k+1);
    return p;
}

static void shift1(Vec& a) {
    int d=int(a.size())-1;
    for(int j=d-1;j>=0;j--)
        for(int i=j;i<d;i++) a[i]+=a[i+1];
}

// Return descending coefficients of (x+1)^d Q(R*(x-1)/(x+1)), cleared of fractions.
static Vec cayley(Vec p,int k,int m,int n) {
    const long g=std::gcd(k,m*n);
    long a=m*n/g,b=k/g;
    Z l=1,r=1;
    for(size_t j=0;j<p.size();j++) {
        p[j]*=l; p[p.size()-1-j]*=r;
        l*=a;r*=b;
    }
    shift1(p);
    for(size_t j=0;j<p.size();j++) {
        p[j]<<=j;
        if(j&1) p[j]=-p[j];
    }
    std::reverse(p.begin(),p.end());
    shift1(p);
    std::reverse(p.begin(),p.end());
    return p;
}

struct Row {
    Vec lo,hi;
    bool scale(int bits) {
        long width=0;
        for(size_t j=0;j<hi.size();j++) {
            if(lo[j]<=0 || hi[j]<lo[j])return false;
            width=std::max(width,long(mpz_sizeinbase(hi[j].get_mpz_t(),2)));
        }
        const long s=width-bits;
        if(s>0)for(size_t j=0;j<hi.size();j++){
            lo[j]>>=s;
            if(lo[j]==0)return false;
            mpz_cdiv_q_2exp(hi[j].get_mpz_t(),hi[j].get_mpz_t(),s);
        }
        return true;
    }
};

static bool routh(const Vec& p,int bits){
    Row u,v,w;
    for(size_t i=0;i<p.size();i++) ((i&1)?v:u).lo.push_back(p[i]);
    u.hi=u.lo; v.hi=v.lo;
    if(!u.scale(bits) || !v.scale(bits))return false;
    while(u.lo.size()>1){
        w.lo.resize(u.lo.size()-1);
        w.hi.resize(u.lo.size()-1);
        for(size_t j=1;j<u.lo.size();j++){
            w.lo[j-1]=v.lo[0]*u.lo[j]; w.hi[j-1]=v.hi[0]*u.hi[j];
            if(j<v.lo.size()){
                w.lo[j-1]-=u.hi[0]*v.hi[j]; w.hi[j-1]-=u.lo[0]*v.lo[j];
            }
        }
        if(!w.scale(bits))return false;
        std::swap(u,v);
        std::swap(v,w);
    }
    return true;
}

int main(int argc,char** argv) {
    if(argc<4 || argc>5) {std::cerr<<"usage: disk_exact k start_m stop_m_exclusive [threads]\n";return 2;}
    int k=std::stoi(argv[1]), start=std::stoi(argv[2]), stop=std::stoi(argv[3]);
    int jobs=argc==5?std::stoi(argv[4]):4;
    must(2<=k && k<=64 && k<=start && start<stop && stop<=30000 && jobs>=1 && jobs<=32);
    auto tick=omp_get_wtime();
    long count=0;
    int worst=0;
    #pragma omp parallel for schedule(dynamic,1) num_threads(jobs) reduction(+:count) reduction(max:worst)
    for(int m=stop-1;m>=start;m--) {
        for(int n=k;n<=m;n++) {
            Vec p=cayley(polynomial(k,m,n),k,m,n);
            int bits=2*k*k+64;
            while(!routh(p,bits)) {
                bits*=2;
                if(bits>32768) {std::cerr<<"unproved "<<k<<" "<<m<<" "<<n<<"\n"; std::abort();}
            }
            count++;
            worst=std::max(worst,bits);
        }
    }
    must(count==long(stop-start)*(start+stop-2*k+1)/2);
    std::cout<<"{\"k\":"<<k<<",\"first_m\":"<<start<<",\"stop_m_exclusive\":"<<stop
             <<",\"cases\":"<<count<<",\"max_bits\":"<<worst<<"}"<<std::endl;
    std::cerr<<"Checked "<<count<<" in "<<omp_get_wtime()-tick<<" seconds\n";
    return 0;
}
