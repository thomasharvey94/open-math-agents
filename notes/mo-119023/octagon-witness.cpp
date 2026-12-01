// Search independently sampled integer point sets. Only checked witnesses count.
#define main upper_bound_main
#include "octagon.cpp"
#undef main
#include <random>
array<int,8> xs,ys;
ofstream coordinates;
void save(int graph,const Ring &r){
  coordinates<<graph;
  for(int j=0;j<n;++j)coordinates<<" "<<xs[r.p[j]]<<" "<<ys[r.p[j]];
  coordinates<<"\n";
}
int main(int argc,char**argv){
  if(argc!=6)return 1;
  ifstream in(argv[1]); coordinates.open(argv[2]);
  in>>n>>nf;if(!in||n<5||n>8)return 2;
  faces.resize(nf);diagonals.resize(nf);for(int i=0;i<nf;++i)in>>faces[i]>>diagonals[i];
  if(!in)return 3;prepare();onGraph=save;
  mt19937 gen(stoul(argv[5]));int goal=stoi(argv[4]);
  for(unsigned round=0;round<stoul(argv[3]);++round){
    int range=15+gen()%95;
    for(int i=0;i<n;++i){xs[i]=(i?xs[i-1]:0)+1+gen()%12;ys[i]=int(gen()%range);}
    bool generic=true;
    for(int h=0;h<nt;++h){auto [a,b,c]=triples[h];int d=(xs[b]-xs[a])*(ys[c]-ys[a])-(xs[c]-xs[a])*(ys[b]-ys[a]);
      signs[h]=(d>0)-(d<0);signs[h+nt]=-signs[h];if(!d){generic=false;break;}}
    if(!generic)continue;
    read_table();
    if((tables%500)==0 && count(seen.begin(),seen.end(),true)>=goal)break;
  }
  cout<<tables<<" sampled general-position point sets, "<<count(seen.begin(),seen.end(),true)<<" labelled diagonal graphs\n";
}
