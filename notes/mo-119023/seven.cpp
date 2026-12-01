// Enumerate necessary orientation tables for simple, possibly non-strict polygons.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using Mask = uint64_t;
struct Ring {
  vector<int> between, triples;
  vector<array<int,4>> crossings;
};
int n, nt, nf;
array<int,112> signs{};
vector<Mask> faces;
vector<Ring> rings;
vector<vector<int>> actions;
vector<array<int,4>> quads;
vector<vector<pair<int,int>>> rules;
bool allowed[5][81]{};
set<Mask> observed;
uint64_t total=0;

void boundary_checks(){
  ++total;
  for(auto const &r:rings){
    bool ok=true;
    for(auto const &q:r.crossings){
      if(signs[q[0]]*signs[q[1]]<0 && signs[q[2]]*signs[q[3]]<0){ok=false;break;}
    }
    if(!ok)continue;
    for(int t:r.between) if(!signs[t]){ok=false;break;}
    if(!ok)continue;
    Mask positive=0, family=0;
    for(int i=0;i<nt;++i)if(signs[r.triples[i]]>0)positive|=Mask(1)<<i;
    for(int i=0;i<nf;++i)if((positive&faces[i])==faces[i])family|=Mask(1)<<i;
    if(family)observed.insert(family);
  }
}
void enumerate(int i){
  if(i==nt){boundary_checks();return;}
  for(int v=-1;v<=1;++v){
    signs[i]=v; signs[i+nt]=-v;
    bool ok=true;
    for(auto [q,j]:rules[i]){
      int code=0;
      for(int k=0;k<=j;++k)code=3*code+1+signs[quads[q][k]];
      if(!allowed[j+1][code]){ok=false;break;}
    }
    if(ok)enumerate(i+1);
  }
}
int main(int argc,char **argv){
  if(argc!=3)return 1;
  ifstream in(argv[1]); ofstream out(argv[2]);
  in>>n>>nt>>nf;
  if(!in || n<5 || n>7)return 2;
  faces.resize(nf); for(auto&v:faces)in>>v;
  int nq,nr;in>>nq;quads.resize(nq);rules.resize(nt);
  for(int i=0;i<nq;++i)for(int j=0;j<4;++j){
    in>>quads[i][j];rules[quads[i][j]].push_back({i,j});
  }
  in>>nr;rings.resize(nr);
  for(auto &r:rings){
    int a,b;in>>a;r.between.resize(a);for(int &t:r.between)in>>t;
    in>>b;r.crossings.resize(b);for(auto &q:r.crossings)for(int &t:q)in>>t;
    r.triples.resize(nt);for(int &t:r.triples)in>>t;
  }
  actions.resize(2*n,vector<int>(nf));
  for(auto &a:actions)for(int &v:a)in>>v;
  if(!in)return 3;
  for(int i=0;i<81;++i){
    int s=i;
    array<int,4> a{};
    for(int j=3;j>=0;--j){a[j]=s%3-1;s/=3;}
    int zero=count(a.begin(),a.end(),0);
    if(zero!=4 && (zero>1 || (!is_sorted(a.begin(),a.end()) && !is_sorted(a.rbegin(),a.rend()))))continue;
    int code=0;
    for(int j=0;j<4;++j){code=3*code+1+a[j];allowed[j+1][code]=true;}
  }
  enumerate(0);
  set<Mask> families;
  for(Mask f:observed)for(auto &a:actions){
    Mask g=0;for(int i=0;i<nf;++i)if((f>>i)&1)g|=Mask(1)<<a[i];
    families.insert(g);
  }
  for(Mask f:families)out<<f<<"\n";
  cout<<n<<" vertices, "<<total<<" sign tables, "<<observed.size()<<" raw masks, "<<families.size()<<" labelled families in upper bound\n";
}
