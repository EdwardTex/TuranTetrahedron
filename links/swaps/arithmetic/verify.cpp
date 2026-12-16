#include <bits/stdc++.h>
using namespace std;
using M = __uint128_t;
int first(M x) {
  uint64_t t = x;
  return t ? __builtin_ctzll(t) : 64 + __builtin_ctzll(x >> 64);
}
M single(int x) { return M(1) << x; }
int id(int i, int j, int k) { return 25 * i + 5 * j + k; }
// Equality in positive variables and complemented negative variables.
struct Eq {
  M pos = 0, neg = 0;
  int val[125] = {}, t = 0;
  void add(int a, int c) {
    assert(!val[a] && c);
    val[a] = abs(c);
    if (c < 0) {
      neg |= single(a);
      t -= c;
    } else
      pos |= single(a);
  }
};
struct Search {
  vector<M> forbid, needed;
  vector<Eq> eq;
  int cost[125] = {};
  long long count = 0;
  void init(array<int, 6> w) {
    for (int i = 0; i < 5; i++)
      for (int j = 0; j < 5; j++)
        for (int k = 0; k < 5; k++) {
          cost[id(i, j, k)] =
              w[i] * w[j] * w[k] * (i == j || j == k || i == k ? 3 : 2);
          for (int l = 0; l < 5; l++)
            forbid.push_back(single(id(i, j, k)) | single(id(i, j, l)) |
                             single(id(i, k, l)) | single(id(j, k, l)));
        }
    for (int i = 0; i < 5; i++)
      for (int j = i + 1; j < 5; j++) {
        Eq a, b;
        for (int k = 0; k < 5; k++) {
          a.add(id(i, j, k), w[k]);
          a.add(id(j, i, k), -w[k]);
          b.add(id(k, i, j), w[k]);
          b.add(id(k, j, i), -w[k]);
        }
        eq.push_back(a);
        eq.push_back(b);
      }
    for (int i = 0; i < 5; i++) {
      M any = 0;
      for (int j = 0; j < 5; j++)
        any |= single(id(i, i, j)) | single(id(i, j, i)) | single(id(j, i, i));
      needed.push_back(any);
      Eq a, b, c;
      a.t = b.t = c.t = w[5];
      for (int j = 0; j < 5; j++)
        for (int k = 0; k < 5; k++) {
          int z = w[j] * w[k];
          a.add(id(i, j, k), z);
          b.add(id(j, i, k), z);
          c.add(id(j, k, i), z);
        }
      eq.push_back(a);
      eq.push_back(b);
      eq.push_back(c);
    }
  }
  bool dfs(M yes = 0, M no = 0) {
    count++;
    while (true) {
      M old = yes | no;
      for (M c : needed)
        if (!(yes & c)) {
          M b = c & ~no;
          if (!b)
            return false;
          if (!(b & (b - 1)))
            yes |= b;
        }
      for (M c : forbid)
        if (!(no & c)) {
          M b = c & ~yes;
          if (!b)
            return false;
          if (!(b & (b - 1)))
            no |= b;
        }
      for (auto &a : eq) {
        M f = (a.pos | a.neg) & ~(yes | no);
        int t = a.t;
        M g = (a.pos & yes) | (a.neg & no);
        while (g) {
          t -= a.val[first(g)];
          g &= g - 1;
        }
        if (t < 0)
          return false;
        if (!f) {
          if (t)
            return false;
          continue;
        }
        int s = 0, maxv = 0;
        g = f;
        int gcd0 = 0;
        while (g) {
          int v = a.val[first(g)];
          s += v;
          if (gcd0 != 1)
            gcd0 = gcd(v, gcd0);
          maxv = max(maxv, v);
          g &= g - 1;
        }
        if (s < t || t % gcd0)
          return false;
        // Test individual literals by the exact subset sums without that
        // literal.
        if (__builtin_popcountll(f) + __builtin_popcountll(f >> 64) <= 16 ||
            !yes) {
          bitset<1024> mask(1);
          g = f;
          while (g) {
            mask |= mask << a.val[first(g)];
            g &= g - 1;
          }
          if (!mask[t])
            return false;
          g = f;
          while (g) {
            int i = first(g), v = a.val[i];
            M b = single(i);
            g &= g - 1;
            M r = f ^ b;
            bitset<1024> a0(1);
            while (r) {
              a0 |= a0 << a.val[first(r)];
              r &= r - 1;
            }
            if (v > t || !a0[t - v]) {
              yes |= b & a.neg;
              no |= b & a.pos;
            }
            if (!a0[t]) {
              yes |= b & a.pos;
              no |= b & a.neg;
            }
          }
          if (yes & no)
            return false;
        } else if (t < maxv || s - t < maxv) {
          g = f;
          while (g) {
            int i = first(g), v = a.val[i];
            M b = single(i);
            g &= g - 1;
            if (v > t) {
              yes |= b & a.neg;
              no |= b & a.pos;
            }
            if (v > s - t) {
              yes |= b & a.pos;
              no |= b & a.neg;
            }
          }
          if (yes & no)
            return false;
        }
      }
      if (old == (yes | no))
        break;
    }
    int x = -1, mc = 0;
    for (int i = 0; i < 125; i++)
      if (!((yes | no) & single(i)) && cost[i] > mc)
        mc = cost[i], x = i;
    if (x < 0)
      return true;
    return dfs(yes | single(x), no) || dfs(yes, no | single(x));
  }
};
int main() {
  vector<array<int, 6>> sets;
  array<int, 6> w;
  while (cin >> w[0] >> w[1] >> w[2] >> w[3] >> w[4] >> w[5])
    sets.push_back(w);
  assert(sets.size() == 1991);
  long long nodes = 0;
#pragma omp parallel for schedule(dynamic, 1) reduction(+ : nodes)
  for (int i = 0; i < (int)sets.size(); i++) {
    assert(accumulate(sets[i].begin(), sets[i].begin() + 5, 0) <= 30 &&
           sets[i][5] <= 900);
    Search s;
    s.init(sets[i]);
    bool ok = s.dfs();
    assert(!ok);
    nodes += s.count;
  }
  printf("cases %zu search nodes %lld feasible 0\n", sets.size(), nodes);
}
