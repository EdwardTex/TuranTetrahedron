// External cross-check of Concrete.lean. Build with g++ -O3 -std=c++17
// -fopenmp -mbmi2 audit_concrete.cpp -o audit_concrete and run in formal/.
// Inputs: score.dat, concrete.bin, rows.dat, table.lo, table.gap.
// Every one of the 5040 permutations is used. No catalogue incidence tables,
// upstream code, or floating-point arithmetic are needed.
#ifdef NDEBUG
#error Assertions are required
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <immintrin.h>
#include <map>
#include <omp.h>
#include <vector>
using namespace std;
using u = uint64_t;
using z = __int128;
constexpr int N = 1295600;
constexpr z D = 1000000000, L = 557260814;
constexpr u bias = u(1)<<63;
vector<u> data64(const char *path, size_t n) {
    vector<u> x(n);
    ifstream file(path,ios::binary);
    assert(file.read(reinterpret_cast<char*>(x.data()),n*8));
    assert(file.get()==EOF);
    return x;
}
vector<u> packet;
z coeff(int i) { return z(packet.at(i))-bias; }
struct Group {
    int b, g, radix, lookup, ext, dim;
    vector<int> start;
    vector<z> gram;
    void build() {
        assert(lookup>=23580 && lookup+ext==start.front());
        dim = 1+*max_element(packet.begin()+lookup,packet.begin()+lookup+ext);
        assert(0<dim && dim<=1024);
        gram.resize(dim*dim);
        for (int s : start) {
            vector<int64_t> a(dim);
            for (int j=0;j<dim;j++) {
                z v=coeff(s+j);
                assert(-z(1ULL<<33)<v && v<z(1ULL<<33));
                a[j]=v;
            }
            for (int i=0;i<dim;i++) for (int j=0;j<dim;j++)
                gram[i*dim+j]+=z(a[i])*a[j];
        }
    }
    z dot(int x, int y) const {
        auto i=packet[lookup+x/radix], j=packet[lookup+y/radix];
        return gram[i*dim+j];
    }
};
vector<Group> groups;
const Group* registry[7][1024];
constexpr int rad[7]={1,1,16,1,2,1024,16};
constexpr int sizes[7]={2,16,1024,16,1024,1<<20,1024};
inline z product(int b, int x, int y) {
    // Both flags have the very same ordered roots.
    const auto *g=registry[b][x%rad[b]];
    return g ? g->dot(x,y) : 0;
}
int tri[7][7][7];
int projected(const vector<int>& p, u m) {
    int j=0,v=0;
    for (int c=0;c<(int)p.size();c++)
        for (int a=0;a<c;a++) for (int b=a+1;b<c;b++,j++)
            v |= ((m>>tri[p[a]][p[b]][p[c]])&1)<<j;
    return v;
}
template<int... vs> inline int submask(u m) {
    // Increasing subsequences preserve the (last,first,second) triple order.
    static const u bits=[]{
        u t=0;
        constexpr int W[] = {vs...};
        for (int a : W) for (int b : W) if(a<b) for (int c : W) if(b<c)
            t|=u(1)<<tri[a][b][c];
        return t;
    }();
#ifdef __BMI2__
    return _pext_u64(m,bits);
#else
    u r=0,v=1; for (u t=bits;t;t&=t-1,v*=2) if (m&(t&-t)) r|=v; return r;
#endif
}
z alpha[16], beta[1024], filters[65536];
int hit[1024];
struct Perm { u map[5][128]; };
Perm perms[5040];
void prepare() {
    packet=data64("concrete.bin",2578636);
    for(int j=0;j<4300;j++) {
        auto k=2080+j*5;
        for(int i=0;i<5;i++) assert(packet[k+i]<packet.size());
        int b=packet[k],g=packet[k+1],r=packet[k+2],l=packet[k+3];
        assert(b<7 && g<r && r==rad[b]);
        if(groups.empty() || groups.back().b!=b || groups.back().g!=g)
            groups.push_back({b,g,r,l,sizes[b]/r,0,{},{}});
        assert(groups.back().lookup==l);
        groups.back().start.push_back(packet[k+4]);
    }
    assert(groups.size()==36);
    #pragma omp parallel for schedule(dynamic)
    for(int i=0;i<36;i++) groups[i].build();
    for(auto& g:groups) {
        assert(!registry[g.b][g.g]);
        registry[g.b][g.g]=&g;
    }
    // Compare the ASCII version consumed by Lean and all root metadata.
    vector<u> expected=packet;
    expected.resize(packet.size()+4*7*1024);
    for(const auto& g:groups) {
        const size_t j=packet.size()+4*(1024*g.b+g.g);
        expected[j]=g.start.size();
        expected[j+1]=g.dim;
        expected[j+2]=g.lookup;
        expected[j+3]=g.start.front();
        for(size_t i=0;i<g.start.size();i++)
            assert(size_t(g.start[i])==g.start.front()+i*g.dim);
    }
    ifstream ascii("score.dat",ios::binary);
    for(auto v:expected) {
        for(int i=0;i<10;i++) {
            assert(ascii.get()==int(v%90)+33);
            v/=90;
        }
        assert(v==0);
    }
    assert(ascii.get()==EOF);
    int id=0;
    for(int c=0;c<7;c++) for(int a=0;a<c;a++) for(int b=a+1;b<c;b++) {
        array<int,3> p={a,b,c};
        do tri[p[0]][p[1]][p[2]]=id; while(next_permutation(p.begin(),p.end()));
        id++;
    }
    for(int i=0;i<16;i++) {
        assert(packet[i]<(1ULL<<50));
        alpha[i]=coeff(16+projected({3,0,1,2},i));
    }
    for(int i=0;i<1024;i++) {
        beta[i]=coeff(32+projected({4,0,1,2,3},i));
        assert(packet[1056+i]<65536);
        hit[i]=packet[1056+i];
    }
    for(int i=0;i<65536;i++) for(int j=0;j<16;j++)
        if(i>>j&1) filters[i]+=packet[j];
    array<int,7> p={0,1,2,3,4,5,6};
    int seq=0;
    do {
        u moves[35]{};
        for(int c=0;c<7;c++) for(int a=0;a<c;a++) for(int b=a+1;b<c;b++)
            moves[tri[p[a]][p[b]][p[c]]]=u(1)<<tri[a][b][c];
        for(int j=0;j<5;j++) for(int i=0;i<128;i++) for(int t=0;t<7;t++)
            if(i>>t&1) perms[seq].map[j][i]|=moves[7*j+t];
        seq++;
    } while(next_permutation(p.begin(),p.end()));
    assert(seq==5040);
}
pair<z,z> score(u m) {
    z a=0,b=0;
    for(const auto& p:perms) {
        u x=p.map[0][m&127]|p.map[1][m>>7&127]|p.map[2][m>>14&127]|
            p.map[3][m>>21&127]|p.map[4][m>>28&127];
        int edge=x>>34;
        // Constant, independent and linear pieces.
        z u0=coeff(16+(x&15));
        z u1=alpha[submask<0,1,2,4>(x)],v=beta[x&1023];
        z s=z(200000000)*200000000+u0-u1+v;
        // Gram pieces. For blocks 0, 1 and 2 the unused position is 0.
        a+=product(0,submask<1,2,3>(x),edge);
        a+=product(1,submask<1,2,3,4>(x),submask<1,2,5,6>(x));
        a+=product(2,submask<1,2,3,4,5>(x),submask<1,2,3,4,6>(x));
        a+=product(3,x&15,submask<0,4,5,6>(x));
        a+=product(4,x&1023,submask<0,1,2,5,6>(x));
        a+=product(5,x&1048575,submask<0,1,2,3,4,6>(x));
        int y=submask<0,1,2,3,5>(x),z6=submask<0,1,2,3,6>(x);
        s-=product(6,x&1023,y)+filters[hit[x&1023]&hit[y]&hit[z6]];
        a+=edge*s;
        b-=s;
    }
    // Each factor magnitude is below 2^33. With 4300 products, 5040
    // permutations and a denominator below 2^30, 128 signed bits suffice.
    return {-(D*a+L*b),-(D*a+D*b)};
}
int main() {
    double start=omp_get_wtime();
    assert(__BYTE_ORDER__==__ORDER_LITTLE_ENDIAN__);
    prepare();
    auto lo=data64("table.lo",N*4),gap=data64("table.gap",N*4);
    vector<char> rows(6*(964+N));
    ifstream f("rows.dat",ios::binary);
    assert(f.read(rows.data(),rows.size()) && f.get()==EOF);
    auto lane=[](const vector<u>& t,int i) {
        assert(t[4*i+2]==0 && t[4*i+3]==0 && t[4*i+1]<(1ULL<<59));
        return 1+z(t[4*i])+(z(t[4*i+1])<<64);
    };
    printf("Ready, %d threads, %.3f s\n",omp_get_max_threads(),omp_get_wtime()-start);
    fflush(stdout);
    #pragma omp parallel for schedule(dynamic,64)
    for(int i=0;i<N;i++) {
        u m=0;
        for(int j=5;j>=0;j--) {
            int c=rows[6*(964+i)+j]-33;
            assert(0<=c && c<90);
            m=90*m+c;
        }
        assert(m<(u(1)<<35));
        auto [l,h]=score(m);
        assert(l==2*lane(lo,i) && h-l==2*lane(gap,i));
    }
    printf("Concrete external audit PASS, %d rows x 5040 permutations, %.3f s\n",N,omp_get_wtime()-start);
}
