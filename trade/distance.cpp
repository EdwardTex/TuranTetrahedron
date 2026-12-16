#include <bits/stdc++.h>
using namespace std;
constexpr int N = 13;
struct G {
  int n;
  bool h[N][N][N] = {};
  int twin[N] = {};
  void init() {
    for (int i = 0; i < n; i++)
      for (int j = 0; j < n; j++)
        if (i != j) {
          bool ok = true;
          for (int a = 0; a < n; a++)
            for (int b = 0; b < a; b++)
              if (a != i && a != j && b != i && b != j &&
                  h[i][a][b] != h[j][a][b])
                ok = false;
          if (ok)
            twin[i] |= 1 << j;
        }
  }
};
using B = __uint128_t;
B T[300];
int usedP[20];
int piv[N][N], x[80], y[80], perm[N], n, opt, bestp[N], bestlist[20], nc;
G A, F;
long long visited;
// Branch on the three possible pivots in the first uncovered triple.
// A packing of triples sharing no pair bounds the remaining cost below.
void cover(int d, B m) {
  if (d >= opt)
    return;
  B p = 0;
  int lb = 0;
  B first = 0;
  for (int k = 0; k < nc; k++) {
    if (T[k] & m)
      continue;
    if (!(T[k] & p)) {
      if (!first)
        first = T[k];
      p |= T[k];
      if (++lb + d >= opt)
        return;
    }
  }
  if (!first) {
    opt = d;
    copy(perm, perm + n, bestp);
    copy(usedP, usedP + d, bestlist);
    return;
  }
  for (B a = first; a; a &= a - 1) {
    B l = a & -a;
    usedP[d] = (uint64_t)l ? __builtin_ctzll(l) : 64 + __builtin_ctzll(l >> 64);
    cover(d + 1, m | l);
  }
  return;
}
// Compare all bijections, keeping the lexicographically least representative
// under transpositions of twins on either side. Partial differences persist.
void dfs(int d, int used) {
  if (d == n) {
    visited++;
    cover(0, 0);
    return;
  }
  int lo = 0;
  for (int i = 0; i < d; i++)
    if ((A.twin[d] >> i) & 1)
      lo = max(lo, perm[i] + 1);
  for (int j = lo; j < n; j++) {
    if ((used >> j & 1) || (F.twin[j] & ((1 << j) - 1) & ~used))
      continue;
    perm[d] = j;
    int c = nc;
    for (int a = 0; a < d; a++)
      for (int b = 0; b < a; b++)
        if (A.h[d][a][b] != F.h[j][perm[a]][perm[b]]) {
          T[nc++] =
              (B(1) << piv[d][a]) | (B(1) << piv[d][b]) | (B(1) << piv[a][b]);
        }
    B m = 0;
    int z = 0;
    for (int k = 0; k < nc && z < opt; k++)
      if (!(T[k] & m))
        z++, m |= T[k];
    if (z < opt)
      dfs(d + 1, used | (1 << j));
    nc = c;
  }
}
int main() {
  for (int top : {7, 9, 12}) {
    n = top;
    int p = 0;
    for (int i = 0; i < n; i++)
      for (int j = 0; j < i; j++)
        x[p] = i, y[p] = j, piv[i][j] = p++;
    ifstream in(to_string(n) + ".dat");
    vector<G> V;
    string line;
    while (getline(in, line)) {
      G g;
      g.n = n;
      stringstream s(line);
      string t;
      while (s >> t) {
        sort(t.begin(), t.end());
        do {
          g.h[stoi(t.substr(0, 1), nullptr, 16)][stoi(
              t.substr(1, 1), nullptr, 16)][stoi(t.substr(2, 1), nullptr, 16)] =
              true;
        } while (next_permutation(t.begin(), t.end()));
      }
      g.init();
      V.push_back(g);
    }
    for (int i = 0; i < (int)V.size(); i++)
      for (int j = i + 1; j < (int)V.size(); j++) {
        A = V[i];
        F = V[j];
        opt = 10;
        visited = 0;
        dfs(0, 0);
        cout << n << " " << i << " " << j << " " << opt << " " << visited
             << " ";
        assert(opt < 10);
        {
          for (int k = 0; k < n; k++)
            cout << hex << bestp[k];
          for (int k = 0; k < opt; k++)
            cout << " " << x[bestlist[k]] << y[bestlist[k]];
        }
        cout << dec << endl;
      }
  }
}
