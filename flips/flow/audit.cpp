// Independent audit using augmenting paths instead of subset branching.
// All capacities here use 972/m^3, half of the Lean normalization.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstring>
#include <iostream>
#include <vector>
using namespace std;
int masks[11] = {42, 1925, 234, 981, 1000, 917, 1372, 1086, 1402, 1082, 1986};
bool H(int i, int j, int k) {
  return masks[(j + 11 - i) % 11] >> ((k + 11 - i) % 11) & 1;
}
struct Face {
  int i, j, k;
};
struct Pair {
  int i, j;
  vector<int> F;
  vector<array<int, 3>> S;
};
vector<Face> faces;
vector<Pair> pairs;
void build() {
  for (int i = 0; i < 11; i++)
    for (int j = i; j < 11; j++)
      for (int k = j; k < 11; k++)
        if (H(i, j, k))
          faces.push_back({i, j, k});
  for (int i = 0; i < 11; i++)
    for (int j = i; j < 11; j++) {
      Pair e = {i, j, {}, {}};
      int n = 0;
      for (int k = 0; k < 11; k++)
        n += H(i, j, k) << k;
      for (size_t r = 0; r < faces.size(); r++) {
        auto [a, b, c] = faces[r];
        if ((a == i && b == j) || (b == i && c == j) || (a == i && c == j))
          e.F.push_back(r);
      }
      for (int s = 1; s < 2048; s++) {
        int ban = 0, loops = 0;
        for (int k = 0; k < 11; k++)
          for (int l = 0; l < 11; l++)
            if (H(i, k, l) && H(j, k, l)) {
              if (k == l)
                loops |= 1 << k;
              else if (s >> k & 1)
                ban |= 1 << l;
            }
        if (!(s & ban) && (s | ban) == 2047 && s != n)
          e.S.push_back(
              {s & ~n & ~loops, n & ~s, __builtin_popcount(s & loops)});
      }
      pairs.push_back(e);
    }
}
struct Net {
  int head[256], to[2000], cap[2000], nxt[2000], tot = 0, ts = 0,
                                                 seen[256] = {};
  Net() { memset(head, -1, sizeof head); }
  void arc(int a, int b, int c) {
    assert(tot < 2000);
    nxt[tot] = head[a];
    to[tot] = b;
    cap[tot] = c;
    head[a] = tot++;
  }
  void edge(int a, int b, int c) {
    arc(a, b, c);
    arc(b, a, 0);
  }
  int aug(int x, int c) {
    if (x == 255)
      return c;
    seen[x] = ts;
    for (int e = head[x]; e >= 0; e = nxt[e]) {
      int y = to[e];
      if (seen[y] == ts || !cap[e])
        continue;
      int d = aug(y, min(cap[e], c));
      if (d) {
        cap[e] -= d;
        cap[e ^ 1] += d;
        return d;
      }
    }
    return 0;
  }
};
int w[11];
int calc(int B) {
  constexpr int m = 3, M = 3;
  Net f;
  int total = 0;
  bool used[132] = {};
  for (size_t a = 0; a < pairs.size(); a++) {
    const Pair &e = pairs[a];
    int i = e.i, j = e.j;
    int p = w[i] * w[j] * (i == j ? 1 : 2);
    if (i == j)
      p = w[i] * (w[i] - 1) * m / (m - 1);
    if (!p)
      continue;
    int g = 0;
    for (auto [s, t, l] : e.S) {
      int d = l * p * 3 * (B * M - (i == j ? B * (B - 1) : 0));
      for (int b = s | t; b; b &= b - 1) {
        int k = __builtin_ctz(b);
        int x = p * (m - w[k]);
        if ((k == i || k == j)) {
          if (i == j)
            x = w[i] * (w[i] - 1) * (m - w[i]) * m * m / ((m - 1) * (m - 2));
          else
            x = 2 * w[i] * w[j] * (m - w[k]) * m / (m - 1);
        }
        int u = 0;
        if (i == j)
          u = (k == i ? 2 : 0);
        else if (k == i || k == j)
          u = 1;
        x *=
            2 * M * M - (u + (i == j)) * B * M + (i == j ? u * B * (B - 1) : 0);
        d += (s >> k & 1) ? x : -x;
      }
      g = max(g, d);
    }
    if (!g)
      continue;
    total += g;
    f.edge(254, a, g);
    for (int z : e.F) {
      auto [u, v, t] = faces[z];
      int c = 2 * w[u] * w[v] * w[t];
      if (u == v || v == t)
        c = w[u] * w[t] * (w[v] - 1) * m / (m - 1);
      c *= 2 * M * M - ((u == v || v == t) ? B * M : 0);
      if (!c)
        continue;
      f.edge(a, 70 + z, 1000000000);
      if (!used[z])
        f.edge(70 + z, 255, c);
      used[z] = true;
    }
  }
  while (total > 0) {
    f.ts++;
    int r = f.aug(254, total);
    if (!r)
      break;
    total -= r;
  }
  if (total > 0) {
    for (auto a : w)
      cout << a;
    cout << " net=" << total << " mark=";
    for (size_t a = 0; a < pairs.size(); a++)
      if (f.seen[a] == f.ts)
        cout << " " << pairs[a].i << "," << pairs[a].j;
    cout << endl;
  }
  return total;
}

int main() {
  build();
  assert(faces.size() == 132 && pairs.size() == 66);
  int cnt = 0;
  for (int r = 0; r < (1 << 22); r++) {
    int x = r;
    for (int &a : w) {
      a = x % 4;
      x /= 4;
    }
    bool ok = true;
    for (int i = 1; i < 11; i++) {
      int y = 0;
      for (int j = 10; j >= 0; j--)
        y = 4 * y + w[(j + i) % 11];
      if (y > r) {
        ok = false;
        break;
      }
    }
    if (!ok)
      continue;
    cnt++;
    for (int b = 0; b <= 2; b++)
      if (calc(b))
        return 1;
  }
  cout << cnt << " rotations, " << 3 * cnt << " flow tests passed" << endl;
  return cnt != 381304;
}
