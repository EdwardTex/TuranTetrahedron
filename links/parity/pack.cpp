#include <cstring>
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
using Row=array<int,3>;
int n,hit[3];
bool H[14][14][14];
vector<Row> blocks;
int line(int x,int y,const Row& r){
 return H[x][y][r[0]]+H[x][y][r[1]]+H[x][y][r[2]];
}
void score(){
 int seen[14]={},bad=0,wrong=0;
 int z=blocks.size();
 for(int i=0;i<z;i++)for(int j=0;j<z;j++)if(i!=j)for(int k=0;k<z;k++)if(k!=i&&k!=j){
   for(int x:blocks[i]){
     int cnt=0;
     for(int y:blocks[j]){
        int c=line(x,y,blocks[k]);
        if(c<1||c>2)return;
        cnt+=c;
     }
     seen[x]|=1<<cnt;
     if(cnt!=5)wrong++;
     if((seen[x]&64)&&(seen[x]&42))bad++;
   }
 }
 hit[0]++;hit[1]+=!bad;hit[2]+=!wrong;
}
void rec(int U){
 if(!U){score();return;}
 int x=__builtin_ctz(U);U^=1<<x;
 for(int p=U;p;p&=p-1){
    int y=__builtin_ctz(p);
    for(int q=p&(p-1);q;q&=q-1){
        int z=__builtin_ctz(q);
        blocks.push_back({x,y,z});
        rec(U^(1<<y)^(1<<z));
        blocks.pop_back();
    }
 }
}
int main(int argc,char**argv){
 for(n=9;n<=13;n++){
   ifstream in(string(argv[1])+"/"+to_string(n)+".dat");
   string s;int j=0;
   while(getline(in,s)){
     memset(H,0,sizeof(H));
     istringstream f(s);string t;
     while(f>>t){
        Row p{};
        for(int i=0;i<3;i++)p[i]=stoi(t.substr(i,1),nullptr,16);
        sort(p.begin(),p.end());
        do{H[p[0]][p[1]][p[2]]=true;}while(next_permutation(p.begin(),p.end()));
     }
     fill_n(hit,3,0);
     for(int U=1;U<(1<<n);U++)if(__builtin_popcount(U)==n-n%3)rec(U);
     cout<<n<<" "<<j++<<" "<<hit[0]<<" "<<hit[1]<<" "<<hit[2]<<endl;
   }
   assert((j==array<int,5>{2,20,40,4,138}[n-9]));
 }
}
