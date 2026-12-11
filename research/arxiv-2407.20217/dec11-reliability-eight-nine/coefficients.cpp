// Read one byte per multiplicity (unordered vertex pairs in lexical order).
// Write seven little-endian uint16 counts for retained sizes n-1,...,n+5.
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>

using Wide = unsigned __int128;
constexpr unsigned B = 4096;
constexpr unsigned MAXN = 9;
constexpr unsigned STATES = 1 << MAXN;

long long trees(unsigned n, unsigned char edge[MAXN][MAXN]) {
    // Matrix-tree theorem and fraction-free Gaussian elimination on its cofactor.
    long long a[MAXN][MAXN]{};
    for (unsigned i=0;i<n-1;++i) {
        for (unsigned j=0;j<n;++j) {
            a[i][i]+=edge[i][j];
            if (i!=j && j<n-1) a[i][j]=-edge[i][j];
        }
    }
    long long prev=1;
    for (unsigned k=0;k+2<n;++k) {
        long long pivot=a[k][k];
        if (!pivot) return 0; // positive definiteness for a connected graph
        for (unsigned i=k+1;i+1<n;++i)
            for (unsigned j=k+1;j+1<n;++j)
                a[i][j]=(a[i][j]*pivot-a[i][k]*a[k][j])/prev;
        prev=pivot;
    }
    return a[n-2][n-2];
}

int main(int argc, char** argv) {
    if (argc != 2) return 1;
    const unsigned n = std::atoi(argv[1]);
    if (n < 7 || n > 9) return 1;
    const unsigned end = 1U << n;
    const unsigned edge_slots = n*(n-1)/2;
    unsigned char input[36], degree[STATES], edge[MAXN][MAXN]{};
    Wide all[15], connected[STATES];
    all[0] = 1;
    for (unsigned h=1; h<=14; ++h) all[h] = all[h-1]*(1+B);
    while (std::fread(input, 1, edge_slots, stdin)==edge_slots) {
        unsigned k=0;
        for (unsigned i=0; i<n; ++i)
            for (unsigned j=i+1; j<n; ++j)
                edge[i][j] = edge[j][i] = input[k++];
        degree[0] = 0;
        for (unsigned s=1; s<end; ++s) {
            const unsigned anchor = s & -s;
            const unsigned v = std::countr_zero(anchor);
            const unsigned rest = s ^ anchor;
            unsigned inside = degree[rest];
            for (unsigned z=rest; z; z&=z-1)
                inside += edge[v][std::countr_zero(z)];
            degree[s] = inside;
            // A disconnected induced graph has zero connected polynomial.
            // Counting edges first catches sparse induced sets cheaply.
            if (inside+1 < unsigned(std::popcount(s))) {
                connected[s] = 0;
                continue;
            }
            Wide f = all[inside];
            for (unsigned u=rest; u; u=(u-1)&rest) {
                unsigned t=s^u;
                if (!connected[t]) continue;
                unsigned cut=inside-degree[t]-degree[u];
                if (cut<=6)
                    f -= (connected[t]*all[degree[u]]) << (12*cut);
            }
            // Work modulo B^7. Unsigned wraparound modulo 2^128 preserves
            // these 84 low bits even when a whole intermediate is larger.
            connected[s] = f & ((Wide(1)<<84)-1);
        }
        Wide result = connected[end-1];
        if (trees(n,edge)!=static_cast<long long>((result>>72)&(B-1))) return 4;
        unsigned char out[14];
        for (int failed=0; failed<=6; ++failed) {
            unsigned count = unsigned(result & (B-1));
            out[12-2*failed] = count & 255;
            out[13-2*failed] = count >> 8;
            result >>= 12;
        }
        if (std::fwrite(out,1,14,stdout)!=14) return 2;
    }
    return std::ferror(stdin) ? 3 : 0;
}
