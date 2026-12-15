#ifdef NDEBUG
#error assertions required
#endif
#include <bit>
#include <vector>
#include <array>
#include <unordered_map>
#include <map>
#include <cassert>
#include <cstdint>
#include <algorithm>
#include <fstream>
#include <iostream>
#ifdef __BMI2__
#include <immintrin.h>
#endif
using namespace std;
using U=uint64_t;
using I=int64_t;
using V=array<int,8>;
V orig={0,1,2,3,4,5,6,7};
constexpr int N=1<<20;
int bitId[256],mask[56],n,rep[N];
U keep[8], omit[8][8];
I cost6[N],cost7[3090],deduct[N][6];
vector<unsigned> link[N];
unordered_map<U,I> cross;
U project(U g,U m){
#ifdef __BMI2__
 return _pext_u64(g,m);
#else
 U h=0,s=1;
 while(m){U p=m&-m;if(p&g)h|=s;m^=p;s<<=1;}return h;
#endif
}
U code(int a,int b,int c){return (U(c)<<24)+(min(a,b)<<12)+max(a,b);}
int findrow(U g){
 auto &L=link[g&(N-1)]; unsigned t=(g>>20)<<12;
 auto it=lower_bound(L.begin(),L.end(),t);
 if(it==L.end()||(*it>>12)!=(t>>12))return 0;
 return *it&4095;
}
vector<V> allperm(int l){
 vector<V> v; V p=orig; do{v.push_back(p);}while(next_permutation(p.begin(),p.begin()+l));return v;
}
vector<vector<int>> perms(int l){
 vector<vector<int>> Q;
 for(V p:allperm(l)){
  vector<int> q;
  for(int i=0;i<(l==6?20:35);i++){
   int u=0;for(int j=0;j<l;j++)if(mask[i]>>j&1)u|=1<<p[j];
   q.push_back(bitId[u]);
  } Q.push_back(q);
 }return Q;
}
U movegraph(U g,const vector<int>&q){
 U v=0;while(g){int i=countr_zero(g);v|=1ULL<<q[i];g&=g-1;}return v;
}
int main(int argc,char**argv){
 for(int k=0;k<8;k++)for(int i=0;i<k;i++)for(int j=i+1;j<k;j++){
  int v=(1<<i)|(1<<j)|(1<<k);
  for(int l=0;l<8;l++)if(!(v>>l&1))keep[l]|=1ULL<<n;
  mask[n]=v;bitId[v]=n++;
 }
 for(int i:orig)for(int j:orig)omit[i][j]=keep[i]&keep[j];
 vector<U> G={0};ifstream in("joint.tsv");int ix;U m;string a,b;
 auto P=perms(7);
 while(in>>ix>>m>>a>>b){
  int k=G.size();G.push_back(m);
  for(auto&q:P){U h=movegraph(m,q);link[h&(N-1)].push_back(((h>>20)<<12)+k);}
 }
 assert(G.size()==3090);
 I labelled=0;for(auto&L:link){
  sort(L.begin(),L.end());L.erase(unique(L.begin(),L.end()),L.end());
  for(size_t i=1;i<L.size();i++)assert((L[i-1]>>12)!=(L[i]>>12));
  labelled+=L.size();
 }
 cout<<"labelled "<<labelled<<endl;
 map<V,U> target;ifstream rows("tight.txt");
 while(rows>>m){
  V v;for(int i:orig){rows>>v[i];v[i]++;assert(v[i]==findrow(project(m,keep[i])));}
  assert(m<(1ULL<<56)); sort(v.begin(),v.end());assert(target.emplace(v,m).second);
 }
 assert(target.size()==5075);
 ifstream price(argv[1]);P=perms(6);
 int h,u,v;I y;I cmax=0;auto orders=allperm(6);
 for(int k=0;k<964;k++){
  price>>h>>y;assert(price&&abs(y)<100000000000000LL);
  cmax=max(cmax,y);
  I ds[6];for(I &t:ds){price>>t;assert(price&&0<=t&&t<100000000000000LL);}
  for(int l=0;l<720;l++){
   int g=movegraph(h,P[l]);rep[g]=h+1;cost6[g]=y;
   for(int t=0;t<6;t++)deduct[g][orders[l][t]]=ds[t];
  }
 }
 for(int k=0;k<3090;k++){price>>cost7[k];assert(price&&abs(cost7[k])<100000000000000LL);}
 while(price>>h>>u>>v>>y){
  assert(u>=0&&v>=0&&u<3089&&v<3089&&abs(y)<100000000000000LL);
  cross[code(u+1,v+1,h)]=y;
 }
 assert(price.eof());
 // Hash collisions can only weaken the bound, since we take minima.
 auto deck=[&](U h){
   array<int,7> a;
   for(int i=0;i<7;i++){a[i]=rep[project(h,keep[i])];assert(a[i]);}
   sort(a.begin(),a.end());
   U z=0;for(int x:a)z=z*1009+x;
   return z;
 };
 unordered_map<U,I> lower;
 ifstream list("lower.txt");assert(list);
 int entries=0;
 while(list>>m>>y){
    assert(1730000000LL<=y&&y<42000000000LL);
    U h=deck(m);auto [it,ok]=lower.emplace(h,y);
    if(!ok)it->second=min(it->second,y);
    entries++;
 }
 assert(list.eof()&&entries==31154);
 cout<<"cheap decks "<<lower.size()<<endl;
 I total=0,good=0,hi[9]={},count[9]={};
 constexpr I cheap=1730000000LL;
 for(int t=2;t<=7;t++)hi[t]=56*(8-t)*cheap-10000000;
 I refined=0;
 // Each term below is an upper bound in billionths multiplied by 56.
 hi[0]=56*cmax+56*cost7[0];
 hi[1]=56*cmax+49*cost7[0]+7*(*max_element(cost7+1,cost7+3090));
 map<V,int> seen;
 for(int k=1;k<=3089;k++){
  // Put the largest remaining position with an in-list deletion at 6.
  for(int last=6;last>=0;--last){
  V sw=orig;swap(sw[last],sw[6]);U g=0;
  for(int bit=0;bit<35;bit++)if(G[k]>>bit&1){
    int r=0;for(int i:orig)if(mask[bit]>>i&1)r|=1<<sw[i];
    g|=1ULL<<bitId[r];
  }
  assert(findrow(g)==k);
  for(unsigned z:link[g&(N-1)]){
   int k2=z&4095;
   if(k2<k)continue;
   U m0=g;
   for(int i=0;i<15;i++)if(z>>(12+i)&1)m0|=1ULL<<bitId[mask[20+i]+64];
   for(int s=0;s<64;s++){
    U f=m0;for(int i=0;i<6;i++)if(s>>i&1)f|=1ULL<<bitId[192+(1<<i)];
    total++;
    V d={0,0,0,0,0,0,k2,k};
    int t=2;bool ok=true;
    for(int i=0;i<6;i++){
     d[i]=findrow(project(f,keep[i]));
     if(d[i]>0){if(d[i]<k||sw[i]>last){ok=false;break;}t++;}
    }
    if(!ok)continue;
    if(t==8){
     good++;

     V l=d;sort(l.begin(),l.end());auto it=target.find(l);assert(it!=target.end());
     seen[l]++;
     U r=it->second;
     V ds,q=orig;for(int i:orig)ds[i]=findrow(project(r,keep[i]));
     bool hit=false;
     do{
      bool yes=true;for(int i:orig)if(d[i]!=ds[q[i]]){yes=false;break;}
      if(!yes)continue;
      U y=0;
      for(int i=0;i<56;i++)if(f>>i&1){
       int u=0;for(int j:orig)if(mask[i]>>j&1)u|=1<<q[j];
       y|=1ULL<<bitId[u];
      }
      if(y==r){hit=true;break;}
     }while(next_permutation(q.begin(),q.end()));
     assert(hit);continue;
    }
    I B=0;
    for(int i:orig)B+=7*cost7[d[i]];
    for(int i=0;i<7&&ok;i++)for(int j=i+1;j<8;j++){
      int r=project(f,omit[i][j]);if(!rep[r]){ok=false;break;}
      B+=2*cost6[r];
      if(d[i]&&d[j]){
       auto it=cross.find(code(d[i],d[j],rep[r]-1));if(it!=cross.end())B+=112*it->second;
      }
    }
    if(!ok)continue;
    count[t]++;
    if(B<=hi[t])continue;

    for(int i=0;i<7&&B>hi[t];i++)for(int j=i+1;j<8&&B>hi[t];j++){
      int r=project(f,omit[i][j]),l=0;
      for(int p:orig)if(p!=i&&p!=j){
        if(!(f>>bitId[(1<<i)|(1<<j)|(1<<p)]&1))B-=2*deduct[r][l];
        l++;
      }
    }
    if(B>hi[t]){
      refined++;
      for(int i:orig)if(!d[i]){
        auto it=lower.find(deck(project(f,keep[i])));
        I val=it==lower.end()?42000000000LL:it->second;
        B-=56*(val-cheap);
      }
      hi[t]=max(hi[t],B);
    }
   }
  }
 }
 }
 assert(seen.size()==target.size());
 cout<<"refined "<<refined<<endl;cout<<"tried "<<total<<" covered "<<good<<" full "<<seen.size()<<endl;
 for(int i=0;i<8;i++)cout<<i<<" "<<count[i]<<" "<<hi[i]<<endl;
}
