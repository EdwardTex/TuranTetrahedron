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
