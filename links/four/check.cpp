#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <vector>
#include <cstdint>
#include <omp.h>
using namespace std;
const int M=128;
int n,mask[32],R[36][5],F[24],W[M][17],sz[64],Max[32768];
vector<int> good[32768];
int bits(int q){return __builtin_popcount(q);}
int idx(int a,int b,int c){return (a<<10)|(b<<5)|c;}
int cost[32][6][M],rw[4][7][M];
int main(){
 assert(scanf("%d",&n)==1);assert(n==92 && n<=M);
 for(int i=0;i<n;i++)for(int j=0;j<17;j++)assert(scanf("%d",W[i]+j)==1);
 for(auto &a:mask)assert(scanf("%d",&a)==1);
 for(auto &p:R)for(auto &z:p)assert(scanf("%d",&z)==1);
 for(auto &a:F)assert(scanf("%d",&a)==1);
 for(int t=0;t<64;t++)sz[t]=bits(t);
 // Precompute allowed rainbow masks for each assignment on a triangle.
 for(int t=0;t<32768;t++){
    int l[]={mask[t>>10],mask[(t>>5)&31],mask[t&31]};
    for(int a=0;a<64;a++){
       bool ok=1;
       for(auto &p:R)if((a&p[4])==p[4] && ((l[p[0]]>>p[1])&1) && ((l[p[2]]>>p[3])&1)){ok=0;break;}
       if(ok){good[t].push_back(a);Max[t]=max(Max[t],bits(a));}
    }
    sort(good[t].begin(),good[t].end(),[](int i,int j){return sz[i]>sz[j];});
 }
 for(int i=0;i<n;i++){
   for(int j=0;j<6;j++)for(int a=0;a<32;a++)cost[a][j][i]=W[i][j*2]*bits(mask[a]&22)+W[i][j*2+1]*bits(mask[a]&104);
   for(int s=0;s<=6;s++)for(int j=0;j<4;j++)rw[j][s][i]=W[i][12+j]*s;
   for(int j=0;j<3;j++)assert(W[i][12+j]>=W[i][13+j]);
 }
 long long all=0,potential=0,work=0,hits=0;
 #pragma omp parallel for schedule(dynamic,1) reduction(+:all,potential,work,hits) collapse(2)
 for(int a=0;a<32;a++)for(int b=0;b<32;b++)
 for(int c=0;c<32;c++)for(int d=0;d<32;d++)for(int e=0;e<32;e++){
    int v[M];int A=idx(a,b,d),B=idx(a,c,e);
    int u=Max[A],z=Max[B];
    for(int i=0;i<n;i++)v[i]=cost[a][0][i]+cost[b][1][i]+cost[c][2][i]+cost[d][3][i]+cost[e][4][i]+rw[0][u][i]+rw[1][z][i]-W[i][16];
    for(int f=0;f<32;f++){
        // The four rainbow counts sum to at most 18. The last is cheapest.
        int C=idx(b,c,f),D=idx(d,e,f),s=Max[C],t=min(Max[D],18-u-z-s);
        all++;
        int bound=0;
        for(int i=0;i<n;i++)bound=max(bound,v[i]+cost[f][5][i]+rw[2][s][i]+rw[3][t][i]);
        if(!bound)continue;
        potential++;
        for(int i=0;i<n;i++){
           int lim=v[i]+cost[f][5][i]+rw[2][s][i]+rw[3][Max[D]][i];
           if(lim<=0)continue;
           auto ex=[&](int j,int s,int k){return (s-sz[k])*W[i][12+j];};
           for(int x:good[A]){
             int l=lim-ex(0,u,x);if(l<=0)break;
             for(int y:good[B]){
              int m=l-ex(1,z,y);if(m<=0)break;
              for(int p:good[C]){
               int o=m-ex(2,s,p);if(o<=0)break;
               for(int q:good[D]){
                if(o<=ex(3,Max[D],q))break;
                int U=x|(y<<6)|(p<<12)|(q<<18);bool ok=1;
                for(int r:F)if((U&r)==r){ok=0;break;}
                work++;if(ok){
                array<int,10> row={mask[a],mask[b],mask[c],mask[d],mask[e],mask[f],x,y,p,q};
                array<int,10> pos={22,104,104,22,22,0,63,63,63,0};
                array<int,10> neg={104,22,22,104,104,0,63,63,0,63};
                assert(i==79 && (row==pos || row==neg) && o-ex(3,Max[D],q)==1);
                hits++;printf("witness %d %d %d %d %d %d %d %d %d %d %d\n",i,mask[a],mask[b],mask[c],mask[d],mask[e],mask[f],x,y,p,q);}
               }
              }
             }
           }
        }
    }
 }
 assert(hits==2 && all==(1LL<<30));
 printf("assignments %lld candidates %lld final checks %lld equalities %lld\n",all,potential,work,hits);
}
