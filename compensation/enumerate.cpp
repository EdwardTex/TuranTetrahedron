#include <bits/stdc++.h>
using namespace std;
using M = __uint128_t;
constexpr int N = 16;
struct Graph {
  int n = 0, d[N]{}, c[N][N]{}, order[N]{};
  bool h[N][N][N]{};
  vector<array<int, 3>> f;
  void add(int i, int j, int k) {
    f.push_back({i, j, k});
    d[i]++;
    d[j]++;
    d[k]++;
    c[i][j]++;
    c[j][i]++;
    c[i][k]++;
    c[k][i]++;
    c[j][k]++;
    c[k][j]++;
    h[i][j][k] = h[i][k][j] = h[j][k][i] = h[j][i][k] = h[k][i][j] =
        h[k][j][i] = true;
  }
  vector<vector<int>> inv() {
    vector<vector<int>> v;
    for (int i = 0; i < n; i++) {
      vector<int> r;
      for (int j = 0; j < n; j++)
        r.push_back(c[i][j]);
      sort(r.begin(), r.end());
      v.push_back(r);
    }
    sort(v.begin(), v.end());
    iota(order, order + n, 0);
    sort(order, order + n, [&](int i, int j) { return d[i] < d[j]; });
    return v;
  }
  bool iso(const Graph &b, int t = 0, int u = 0) const {
    if (t == n)
      return true;
    int i = order[t];
    static int a[N];
    for (int j = 0; j < n; j++)
      if (d[i] == b.d[j] && !(u >> j & 1)) {
        bool ok = true;
        for (int r = 0; r < t && ok; r++) {
          int k = order[r];
          if (c[i][k] != b.c[j][a[k]])
            ok = false;
          for (int s = 0; s < r && ok; s++) {
            int l = order[s];
            if (h[i][k][l] != b.h[j][a[k]][a[l]])
              ok = false;
          }
        }
        a[i] = j;
        if (ok && iso(b, t + 1, u | (1 << j)))
          return true;
      }
    return false;
  }
  bool saturated() {
    for (int i = 0; i < n; i++)
      for (int j = 0; j < i; j++)
        for (int k = 0; k < j; k++)
          if (!h[i][j][k]) {
            bool ok = false;
            for (int z = 0; z < n; z++)
              if (h[i][j][z] && h[i][k][z] && h[j][k][z])
                ok = true;
            if (!ok)
              return false;
          }
    return true;
  }
};
#ifndef TRADE_GRAPH_ONLY
map<vector<vector<int>>, vector<Graph>> nextg;
M bit[N][N], star[N];
int x[128], y[128], n, k, need[N];
vector<M> tri;
long long calls, found;
Graph g;
int pc(M m) { return __builtin_popcountll(m) + __builtin_popcountll(m >> 64); }
int ctz(M m) {
  return uint64_t(m) ? __builtin_ctzll(m) : 64 + __builtin_ctzll(m >> 64);
}
void dfs(M s, M fixed) {
  ++calls;
  int bud = pc(s) - k;
  if (bud < 0 || pc(fixed) > k)
    return;
  int cost = 0;
  for (int i = 0; i < n; i++) {
    if (pc(star[i] & s) < need[i])
      return;
    cost += max(need[i], pc(star[i] & fixed));
    if (pc(star[i] & s) == need[i])
      fixed |= star[i] & s;
  }
  if (cost > 2 * k || pc(fixed) > k)
    return;
  M used = 0, br = 0;
  int cnt[128] = {}, score = 0;
  for (M t : tri)
    if (!(t & ~s)) {
      M r = t & ~fixed;
      if (!r)
        return;
      if (!(r & (r - 1))) {
        dfs(s ^ r, fixed);
        return;
      }
      if (!(used & r)) {
        if (--bud < 0)
          return;
        used |= r;
      }
      int v = pc(r) == 2 ? 100 : 0;
      for (M m = r; m; m &= m - 1)
        v += ++cnt[ctz(m)];
      if (v > score)
        score = v, br = r;
    }
  if (!br) {
    if (pc(s) > k) {
      M r = (s ^ fixed) & -(s ^ fixed);
      dfs(s ^ r, fixed);
      dfs(s, fixed | r);
      return;
    }
    Graph h = g;
    h.n++;
    for (M m = s; m; m &= m - 1) {
      int i = ctz(m);
      h.add(n, x[i], y[i]);
    }
    ++found;
    auto &list = nextg[h.inv()];
    for (auto &b : list)
      if (h.iso(b))
        return;
    list.push_back(h);
    return;
  }
  while (br) {
    M r = br & -br;
    dfs(s ^ r, fixed);
    br ^= r;
    fixed |= r;
  }
}
int main() {
  int target[] = {0, 0, 0, 1, 3, 7, 14, 23, 36, 54, 75, 102, 136, 174};
  int low[16] = {};
  low[13] = target[13];
  for (int i = 13; i >= 4; i--)
    low[i - 1] = low[i] - 3 * low[i] / i;
  Graph seed;
  seed.n = 2;
  vector<Graph> graphs{seed};
  for (n = 2; n < 13; n++) {
    int p = 0;
    fill(star, star + N, 0);
    for (int i = 0; i < n; i++)
      for (int j = 0; j < i; j++) {
        x[p] = i;
        y[p] = j;
        M b = M(1) << p++;
        star[i] |= b;
        star[j] |= b;
        bit[i][j] = bit[j][i] = b;
      }
    calls = found = 0;
    nextg.clear();
    for (auto &base : graphs) {
      g = base;
      tri.clear();
      for (auto [i, j, l] : g.f)
        tri.push_back(bit[i][j] | bit[i][l] | bit[j][l]);
      for (int goal = low[n + 1]; goal <= target[n + 1]; goal++) {
        k = goal - g.f.size();
        if (k * (n + 1) > 3 * goal)
          continue;
        for (int i = 0; i < n; i++)
          need[i] = k - g.d[i];
        dfs((M(1) << p) - 1, 0);
      }
    }
    graphs.clear();
    ofstream out(to_string(n + 1) + ".dat");
    for (auto &[_, list] : nextg)
      for (auto &h : list) {
        graphs.push_back(h);
        if (h.f.size() == target[n + 1])
          assert(h.saturated());
        if (h.f.size() != target[n + 1])
          continue;
        for (auto [i, j, l] : h.f)
          out << hex << i << j << l << " ";
        out << "\n";
      }
    cout << n + 1 << " " << calls << " " << found << " " << graphs.size() << " "
         << clock() * 1. / CLOCKS_PER_SEC << endl;
  }
}
#endif
