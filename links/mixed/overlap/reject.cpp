// Binary constraints on signed labels, one variable per unordered pair.
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
using Mask = unsigned char;
struct Test { int q; Mask allow[7]; };
vector<Test> adj[78];
using State = array<Mask,78>;
int pairID[13][13], m;
long long visits;
bool ok(int i,int j){
    auto bits=[](int k){return ((k==1||k==2)?1:0) |
        ((k==1||k==3)?2:0) | ((k==0||k==3||k==-2)?4:0);};
    return !(bits(i)&bits(j));
}
bool visit(State s){
    ++visits;
    int p=-1, best=100000;
    for(int i=0;i<m;i++) if(s[i]){
        int score=100*__builtin_popcount(s[i])-int(adj[i].size());
        if(score<best){p=i;best=score;}
    }
    if(p==-1)return true;
    for(int a=s[p];a;a&=a-1){
        int i=__builtin_ctz(a);
        State t=s;
        t[p]=0;
        bool pass=true;
        for(auto &e:adj[p]) if(t[e.q] && !(t[e.q]&=e.allow[i])){
            pass=false;break;
        }
        if(pass&&visit(t))return true;
    }
    return false;
}
int main(){
    string line;
    int count=0;
    while(getline(cin,line)){
        istringstream in(line);
        int n,id,skip;
        in>>n>>id>>skip;
        if(!skip)continue;
        assert(n<=13);
        ifstream g(to_string(n)+".dat");
        string graph;
        for(int i=0;i<=id;i++)assert(getline(g,graph));
        m=0;
        for(int x=0;x<n;x++)for(int y=x+1;y<n;y++){
            adj[m].clear();
            pairID[x][y]=pairID[y][x]=m++;
        }
        istringstream ss(graph);
        string u;
        while(ss>>u){
            sort(u.begin(),u.end());
            do{
                int x=stoi(u.substr(0,1),nullptr,16), y=stoi(u.substr(1,1),nullptr,16),
                    z=stoi(u.substr(2,1),nullptr,16);
                Test e{pairID[x][z],{}};
                for(int i=-3;i<=3;i++)for(int j=-3;j<=3;j++)
                    if(ok(x<y?i:-i,x<z?j:-j))e.allow[i+3]|=1<<(j+3);
                adj[pairID[x][y]].push_back(e);
            }while(next_permutation(u.begin(),u.end()));
        }
        State s{};
        fill_n(s.begin(),m,127);
        if(visit(s))return 1;
        ++count;
    }
    cout<<"No seven-state assignment: "<<count<<" graphs, "<<visits<<" nodes\n";
    return count!=37;
}
