// The hints certify existence only. No decision here is trusted by Lean.
#include <numeric>
int key(const int* p) {
    int r=0; for(int j=6;j>=0;--j)r=7*r+p[j]; return r;
}
void encode(char *dst, uint64_t v) {
    for(int j=0;j<6;++j){dst[j]=33+v%90;v/=90;}
    CHECK_OR_DIE(v==0);
}
int bad(const Env& e, uint64_t m) {
    for (auto& q:e.quads) if(((m>>q[0])&(m>>q[1])&(m>>q[2])&(m>>q[3])&1))return &q-e.quads.data()+1;
    return 0;
}
int main(int argc,char**argv) {
    CHECK_OR_DIE(argc==2);
    ifstream f(argv[1], ios::binary);
    int dims[3];
    f.read((char*)dims,12);
    CHECK_OR_DIE(dims[0]==964&&dims[1]==1295600);
    vector<uint64_t> six(964),seven(1295600);
    f.read((char*)six.data(),8*964);
    f.read((char*)seven.data(),8*1295600);
    CHECK_OR_DIE(f.good());
    int p[7]={0,1,2,3,4,5,6};
    vector<int> rank(823543,-1); // 7^7
    string perms(6*5040,'!'),rows((964+1295600)*6,'!');
    int permId=0;
    do {
        encode(&perms[6*permId],key(p));
        rank[key(p)] = permId++;
    }while(next_permutation(p,p+7));
    ofstream("perms.dat",ios::binary)<<perms;
    for(int i=0;i<964;++i)encode(&rows[6*i],six[i]);
    unordered_map<uint64_t,int> ix;
    for(int i=0;i<1295600;++i){encode(&rows[6*(964+i)],seven[i]);ix[seven[i]]=i;}
    ofstream("rows.dat",ios::binary)<<rows;
    vector<int> word(1<<20,-1);
    Env e6(6);
    for(int r=0;r<964;++r){
        int q[7]={0,1,2,3,4,5,6};
        do{
            int m=0,inv[7]={0,1,2,3,4,5,6};
            for(int i=0;i<6;++i) inv[q[i]]=i;
            for(int t=0;t<20;++t)if(six[r]>>t&1){
                auto &a=e6.triples[t];
                m|=1<<e6.tidx[q[a[0]]][q[a[1]]][q[a[2]]];
            }
            word[m]=64+r*5040+rank[key(inv)];
        }while(next_permutation(q,q+6));
    }
    string out(6*(1<<20),'!');
    for(int m=0;m<(1<<20);++m){
        if(word[m]<0){word[m]=bad(e6,m);CHECK_OR_DIE(word[m]>0);}
        encode(&out[6*m],word[m]);
    }
    ofstream("six.dat",ios::binary)<<out;
    ofstream g("seven.dat",ios::binary);
    const auto& lookup=ix;
    for(int r=0;r<964;r+=4){
        #pragma omp parallel for schedule(dynamic,2048)
        for(int k=0;k<4*32768;++k){
            auto m=six[r+k/32768]+(uint64_t(k%32768)<<20);
            auto t=bad(G_ENV7,m);
            uint64_t val=t;
            if(!t){
                int img[7];
                auto rep=canon7_exact(m,img);
                auto idx=lookup.at(rep);
                val=64+5040ULL*idx+rank[key(img)];
            }
            encode(&out[6*k],val);
        }
        g.write(out.data(),6*4*32768);
    }
}
