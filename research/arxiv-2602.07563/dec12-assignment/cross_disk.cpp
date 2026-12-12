// Test adapter. The production executable is not modified.
#define main replay_main
#include "disk_exact.cpp"
#undef main

int main(){
    int k,m,n;
    while(std::cin>>k>>m>>n){
        must(k>=2 && k<=32 && k<=n && n<=m && m<30000);
        Vec p=polynomial(k,m,n), h=cayley(p,k,m,n);
        for(auto &x:p)std::cout<<x<<" ";
        std::cout<<"\n";
        for(auto &x:h)std::cout<<x<<" ";
        std::cout<<"\n";
    }
    return 0;
}
