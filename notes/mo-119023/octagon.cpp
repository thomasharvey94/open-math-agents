// Exact upper bounds on families, represented by the union of their legal diagonals.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using U=uint64_t;
struct Ring {array<int,8> p{};array<int,56> tri{};};
struct Crossing {array<int,4> t{};vector<U> banned;};
int n,nt,nd,nw,nf,tab[8][8][8],edge[8][8];
vector<Ring> rings;
vector<U> faces;
vector<int> diagonals;
vector<pair<int,int>> edges;
vector<array<int,3>> triples;
vector<array<int,4>> quads;
vector<vector<pair<int,int>>> rules;
vector<vector<U>> includesEdge,collinear;
vector<Crossing> crossings;
vector<vector<int>> dihedral;
vector<bool> seen;
array<int,112> signs;
bool allowed[5][81]{};
uint64_t tables=0, boundaries=0;

void prepare(){
  for(int a=0;a<n;++a)for(int b=a+1;b<n;++b){
    edge[a][b]=edge[b][a]=edges.size();edges.push_back({a,b});
    for(int c=b+1;c<n;++c)triples.push_back({a,b,c});
  }
  nt=triples.size();
  for(int i=0;i<nt;++i){
    auto [a,b,c]=triples[i];
    tab[a][b][c]=tab[b][c][a]=tab[c][a][b]=i;
    tab[b][a][c]=tab[a][c][b]=tab[c][b][a]=i+nt;
  }
  rules.resize(nt);
  for(int a=0;a<n;++a)for(int b=a+1;b<n;++b)for(int c=b+1;c<n;++c)for(int d=c+1;d<n;++d){
    array<int,4> q={tab[a][b][c],tab[a][b][d],tab[a][c][d],tab[b][c][d]};
    for(int j=0;j<4;++j)rules[q[j]].push_back({int(quads.size()),j});
    quads.push_back(q);
  }
  Ring r;iota(r.p.begin(),r.p.begin()+n,0);
  do {
    for(int i=0;i<nt;++i){auto [a,b,c]=triples[i];r.tri[i]=tab[r.p[a]][r.p[b]][r.p[c]];}
    rings.push_back(r);
  }while(next_permutation(r.p.begin()+1,r.p.begin()+n));
  nw=(rings.size()+63)/64;
  includesEdge.assign(edges.size(),vector<U>(nw));
  for(int k=0;k<int(rings.size());++k)for(int j=0;j<n;++j){
    auto &p=rings[k].p;includesEdge[edge[p[j]][p[(j+1)%n]]][k/64]|=U(1)<<(k%64);
  }
  for(auto [a,b,c]:triples)collinear.push_back(includesEdge[edge[a][c]]);
  for(int e=0;e<int(edges.size());++e)for(int f=e+1;f<int(edges.size());++f){
    auto [a,b]=edges[e];auto [c,d]=edges[f];
    if(a==c||a==d||b==c||b==d)continue;
    Crossing x;
    x.t={tab[a][b][c],tab[a][b][d],tab[c][d][a],tab[c][d][b]};
    x.banned.resize(nw);for(int j=0;j<nw;++j)x.banned[j]=includesEdge[e][j]&includesEdge[f][j];
    crossings.push_back(x);
  }
  vector<int> dg;
  for(auto [a,b]:edges)if(b>a+1 && b-a<n-1)dg.push_back(edge[a][b]);
  nd=dg.size();seen.assign(1<<nd,false);
  for(int s:{1,-1})for(int k=0;k<n;++k){
    vector<int> perm;
    for(int e:dg){auto [a,b]=edges[e];int t=edge[(k+s*a+n)%n][(k+s*b+n)%n];perm.push_back(find(dg.begin(),dg.end(),t)-dg.begin());}
    dihedral.push_back(perm);
  }
  for(int i=0;i<81;++i){
    int v=i;array<int,4>a{};for(int j=3;j>=0;--j){a[j]=v%3-1;v/=3;}
    int z=count(a.begin(),a.end(),0);
    if(z!=4&&(z>1||(!is_sorted(a.begin(),a.end())&&!is_sorted(a.rbegin(),a.rend()))))continue;
    int code=0;for(int j=0;j<4;++j){code=3*code+a[j]+1;allowed[j+1][code]=true;}
  }
}
void (*onGraph)(int,const Ring&)=nullptr;
void read_table(){
  ++tables;
  array<U,79> good;fill_n(good.begin(),nw,~U(0));
  if(rings.size()%64)good[nw-1]=(U(1)<<(rings.size()%64))-1;
  for(int t=0;t<nt;++t)if(!signs[t])for(int j=0;j<nw;++j)good[j]&=~collinear[t][j];
  for(auto const &x:crossings){auto [a,b,c,d]=x.t;
    if(signs[a]*signs[b]<0&&signs[c]*signs[d]<0)for(int j=0;j<nw;++j)good[j]&=~x.banned[j];
  }
  for(int j=0;j<nw;++j)while(good[j]){
    int h=countr_zero(good[j]);good[j]&=good[j]-1;
    const auto &r=rings[64*j+h];
    // A counterclockwise simple polygon makes a strictly left turn at its leftmost point.
    if(signs[tab[r.p[n-1]][0][r.p[1]]]<=0)continue;
    ++boundaries;
    U pos=0;for(int t=0;t<nt;++t)if(signs[r.tri[t]]>0)pos|=U(1)<<t;
    int graph=0;for(int t=0;t<nf;++t)if((pos&faces[t])==faces[t])graph|=diagonals[t];
    if(!graph||seen[graph])continue;
    if(onGraph)onGraph(graph,r);
    for(auto const &perm:dihedral){int g=0;for(int b=0;b<nd;++b)if(graph>>b&1)g|=1<<perm[b];seen[g]=true;}
  }
}
void visit(int i){
  if(i==nt){read_table();return;}
  for(int v=(triples[i][0]==0?0:-1);v<=1;++v){
    signs[i]=v;signs[i+nt]=-v;bool ok=true;
    for(auto [q,j]:rules[i]){int code=0;for(int k=0;k<=j;++k)code=3*code+1+signs[quads[q][k]];
      if(!allowed[j+1][code]){ok=false;break;}}
    if(ok)visit(i+1);
  }
}
int main(int argc,char**argv){
  if(argc!=3)return 1;ifstream in(argv[1]);ofstream out(argv[2]);
  in>>n>>nf;if(!in||n<5||n>8)return 2;faces.resize(nf);diagonals.resize(nf);
  for(int i=0;i<nf;++i)in>>faces[i]>>diagonals[i];if(!in)return 3;
  prepare();visit(0);
  for(int i=0;i<int(seen.size());++i)if(seen[i])out<<i<<"\n";
  cout<<n<<" vertices, "<<tables<<" normalized tables, "<<boundaries<<" positive boundaries, "<<count(seen.begin(),seen.end(),true)<<" labelled diagonal graphs\n"<<flush;
}

