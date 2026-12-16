// Directly decode all 35 root sets from the seven-vertex masks.
// Compare to the independently encoded extension triples in the catalog.
#include <cstdint>
#include <cassert>
#include <cstdio>
#include <immintrin.h>
static inline int project(uint64_t m,uint64_t set){
#ifdef __BMI2__
 return _pext_u64(m,set);
#else
 int a=0,b=1;
 for(;set;set&=set-1,b*=2)if(m&(set&-set))a|=b;
 return a;
#endif
}
extern "C" void scan(int n,const uint64_t* masks,const uint64_t* positions,
 const uint32_t* tab,const uint32_t* packed,const uint32_t* flag,
 const int64_t* weights,int64_t* out,const uint8_t* remap){
 #pragma omp parallel for
 for(int i=0;i<n;i++){
  auto g=masks[i];
  int64_t b=0,a=0,c=0,d=0;
  for(int j=0;j<35;j++){
   auto p=positions+5*j;
   auto t=tab+64*project(g,p[0]);
   auto r=remap+192*j;
   auto hits=t[r[project(g,p[1])]]&t[r[64+project(g,p[2])]]&t[r[128+project(g,p[3])]];
   int64_t w=weights[hits];
   b+=w;if(g&p[4])a+=w;
   auto u=packed[35*i+j];
   assert((u>>19)<4);
   auto q=flag+64*(u>>19);
   auto v=weights[q[(u>>12)&63]&q[(u>>6)&63]&q[u&63]];
   c+=v;if((u>>18)&1)d+=v;
  }
  assert(b==c&&a==d);
  out[2*i]=a;out[2*i+1]=b;
 }
}

// Two fixed roots, two independent two-vertex branches, and one free point.
// The two implementations use distinct index calculations for the 35 triples.
#include <algorithm>
struct Record {int a,b,c,d,e,f,g,h,z;};
extern "C" void branch(int n,const uint64_t *G,const int64_t *v,int64_t *out){
    int idx[7][7][7]={},l=0;
    for(int c=2;c<7;c++)for(int a=0;a<c;a++)for(int b=a+1;b<c;b++){
        int p[]={a,b,c};
        do idx[p[0]][p[1]][p[2]]=l;while(std::next_permutation(p,p+3));
        l++;
    }
    int p[]={0,1,2,3,4,5,6};
    Record list[2520];int k=0;
    auto bit=[&](int i,int j,int h){return idx[p[i]][p[j]][p[h]];};
    do if(p[2]<p[4])list[k++]={bit(0,1,2),bit(0,1,3),bit(0,2,3),bit(1,2,3),bit(0,1,4),bit(0,1,5),bit(0,4,5),bit(1,4,5),bit(2,4,6)};
    while(std::next_permutation(p,p+7));assert(k==2520 && l==35);
    #pragma omp parallel for
    for(int i=0;i<n;i++){
        auto m=G[i];
        auto flag=[&](int a,int b,int c,int d){
            return ((m>>a)&1)|((m>>b&1)<<1)|((m>>c&1)<<2)|((m>>d&1)<<3);
        };
        int64_t a=0,b=0;
        for(auto t:list){
            auto w=v[flag(t.a,t.b,t.c,t.d)]*v[flag(t.e,t.f,t.g,t.h)];
            b+=w;
            if(m>>t.z&1)a+=w;
        }
        out[2*i]=a;out[2*i+1]=b;
    }
}

extern "C" void branch_all(int n,const uint64_t *G,const int64_t *v,const uint8_t *pos,const int64_t *out){
    #pragma omp parallel for
    for(int i=0;i<n;i++){
        auto m=G[i];
        int64_t a=0,b=0;
        for(int j=0;j<5040;j++){
            auto p=pos+j*9;
            int u=0,t=0;
            for(int k=0;k<4;k++){
                u+=((m>>p[k])&1)<<k;
                t+=((m>>p[k+4])&1)<<k;
            }
            auto w=v[u]*v[t];
            b+=w;
            if(m>>p[8]&1)a+=w;
        }
        assert(a==2*out[2*i] && b==2*out[2*i+1]);
    }
}
