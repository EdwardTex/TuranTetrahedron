#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
#include <unordered_set>
using namespace std;
using M=uint64_t;
using V=array<int,8>;
V v={0,1,2,3,4,5,6,7};
int pos[256],tm[56],n;
constexpr int mask=(1<<20)-1;
int rep[1<<20],id[1<<20],can[1<<20];
V perm[1<<20];
int group[964][32768];
vector<int> ls[964];
void init(){
 for(int k=0;k<8;k++)for(int i=0;i<k;i++)for(int j=i+1;j<k;j++)
  pos[tm[n]=(1<<i)|(1<<j)|(1<<k)]=n,n++;
 vector<array<int,20>> b;vector<V> a;
 V p=v;
 do{
  array<int,20> q;
  for(int i=0;i<20;i++) {
   int t=0;for(int j=0;j<6;j++)if(tm[i]>>j&1)t+=1<<p[j];
   q[i]=pos[t];
  }
  b.push_back(q);a.push_back(p);
 }while(next_permutation(p.begin(),p.begin()+6));
 int c=0;
 for(int m=0;m<=mask;m++){
  if(rep[m])continue;
  bool bad=false;
  for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){
   int z=0;for(int k=0;k<20;k++)if(!(tm[k]&((1<<i)|(1<<j))))z|=1<<k;
   if((m&z)==z)bad=true;
  }
  if(bad)continue;
  for(int l=0;l<720;l++){
   int z=0;for(int i=0;i<20;i++)z|=((m>>i)&1)<<b[l][i];
   rep[z]=m+1;can[z]=c;perm[z]=a[l];
  }
  c++;
 }
 assert(c==964);
}
M image(M m,const V &p,int lim){
 M s=0;
 for(int i=0;i<lim;i++){
  int t=tm[i],b=0;
  while(t){b|=1<<p[countr_zero((unsigned)t)];t&=t-1;}
  s|=(m>>pos[b]&1)<<i;
 }
 return s;
}
int get(M m){
 int a=m&mask;
 if(!rep[a])return 0;
 const V&p=perm[a];
 int z=0;
 for(int i=20;i<35;i++){
  int t=tm[i]-64, j=countr_zero((unsigned)t),k=31-countl_zero((unsigned)t);
  z|=((m>>pos[64+(1<<p[j])+(1<<p[k])])&1)<<(i-20);
 }
 return group[can[a]][z];
}
M project(M m,int i){
 V p=v; for(int j=i;j<7;j++)p[j]++;
 return image(m,p,35);
}
int main(int argc,char**argv){
 init();ifstream in(argv[1]);ofstream out(argv[2]);
 int idx=0,z;M m;string a,b;vector<M> rows;
 while(in>>z>>m>>a>>b){
  idx++;rows.push_back(m); V p=v;
  do{
   M y=image(m,p,35);
   int i=y&mask;
   if(rep[i]!=i+1)continue;
   int c=can[i],t=y>>20;
   if(!group[c][t])ls[c].push_back(t);
   assert(!group[c][t]||group[c][t]==idx);
   group[c][t]=idx;
  }while(next_permutation(p.begin(),p.begin()+7));
 }
 cerr<<"loaded "<<idx<<endl;
 long long tries=0,valid=0,count=0;
 for(int r=1;r<=idx;r++){
  M x=rows[r-1];int c=can[x&mask];
  assert(get(x)==r);
  V p=perm[x&mask];
  unordered_set<M>seen;
  for(int e:ls[c]){
   if(group[c][e]<r)continue;
   M h=x;
   for(int i=20;i<35;i++)if(e>>(i-20)&1){
    int t=tm[i]-64; h|=1ULL<<pos[128+(1<<p[countr_zero((unsigned)t)])+(1<<p[31-countl_zero((unsigned)t)])];
   }
   for(int s=0;s<64;s++){
    M H=h;
    for(int i=0;i<6;i++)if(s>>i&1) H|=1ULL<<pos[192+(1<<i)];
    tries++;
    V g={0,0,0,0,0,0,group[c][e],r};
    bool ok=true;
    for(int j=0;j<6;j++){
     g[j]=get(project(H,j));if(g[j]<r){ok=false;break;}
    }
    if(!ok) continue;
    valid++;
    V t=v;
    sort(t.begin(),t.end(),[&](int i,int j){return g[i]<g[j];});
    vector<pair<int,int>> blocks;
    for(int i=0,j=0;i<8;i=j){
     while(j<8&&g[t[j]]==g[t[i]])j++;
     if(j>i+1){sort(t.begin()+i,t.begin()+j);blocks.emplace_back(i,j);}
    }
    auto advance=[&](){for(auto [i,j]:blocks)if(next_permutation(t.begin()+i,t.begin()+j))return true;return false;};
    M key=-1;
    do{key=min(key,image(H,t,56));}while(advance());
    if(!seen.insert(key).second)continue;
    count++;
    out<<H;
    for(int i:g)out<<' '<<i-1;
    out<<'\n';
   }
  }
 }
 cerr<<tries<<" tried "<<valid<<" labelled "<<count<<" classes"<<endl;
}
