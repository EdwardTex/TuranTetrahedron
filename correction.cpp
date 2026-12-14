// Integer sums for the 105 pointed five-subsets of a seven-vertex triple system.
// Input mask has bit indices in lexicographic triple order. Each projection
// packs bits in increasing order, including the five pairs with a common complement.
#include <cstdint>
#include <cstddef>
#ifdef __BMI2__
#include <immintrin.h>
#endif
static inline unsigned pack(uint64_t mask, uint64_t positions) {
#ifdef __BMI2__
    return _pext_u64(mask, positions);
#else
    unsigned out=0, b=1;
    while (positions) {
        if (mask & (positions & -positions)) out |= b;
        positions &= positions-1;
        b <<= 1;
    }
    return out;
#endif
}
extern "C" void compute(size_t n, const int64_t *rows, const int64_t *positions,
                        const int64_t *table, int64_t *result) {
    for (size_t i=0; i<n; ++i) {
        auto m=rows[2*i];
        int64_t A=0, B=0;
        for (int j=0; j<21; ++j) {
            unsigned k=pack(m, positions[2*j])*32 + pack(m,positions[2*j+1]);
            A+=table[2*k]; B+=table[2*k+1];
        }
        result[2*i]=A; result[2*i+1]=B;
    }
}

// For each root set, compute the three induced-subset tests simultaneously.
// Each result pair stores (selected and edge, selected) counts.
extern "C" void select_counts(size_t n, const int64_t *rows,
        const int64_t *pos, const int64_t *tab, int64_t *out) {
    for (size_t i=0; i<n; ++i) {
        auto m=rows[2*i];
        int64_t c[6]={};
        for (int s=0; s<35; ++s) {
            auto r=pos+5*s;
            auto t=tab+64*pack(m,r[0]);
            unsigned hit=t[pack(m,r[1])] & t[pack(m,r[2])] & t[pack(m,r[3])];
            while (hit) {
                int j=__builtin_ctz(hit);
                c[2*j]+=bool(m&r[4]); ++c[2*j+1];
                hit&=hit-1;
            }
        }
        for(int k=0;k<6;++k) out[6*i+k]=c[k];
    }
}
