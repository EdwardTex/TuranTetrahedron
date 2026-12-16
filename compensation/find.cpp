#include <bits/stdc++.h>
using namespace std;
int n, N, L[16][16], O[16], I[16];
vector<int> sets[16];
int pc(int a) { return __builtin_popcount(a); }
bool dfs(int mask) {
  int to = N ^ mask;
  if (pc(to) >= 3) {
    bool any = false;
    for (int a = 0; a < n && !any; a++)
      for (int b = a + 1; b < n && !any; b++)
        for (int c = b + 1; c < n && !any; c++) {
          int T = (1 << a) | (1 << b) | (1 << c);
          if (!(L[a][b] >> c & 1))
            continue;
          bool ok = true;
          for (int m = to; m; m &= m - 1) {
            int x = __builtin_ctz(m);
            if (pc(O[x] & T) != 1 ||
                n - pc(O[x]) - 1 - pc(L[x][__builtin_ctz(O[x] & T)]) > 1) {
              ok = false;
              break;
            }
          }
          if (ok)
            any = true;
        }
    if (!any)
      return false;
  }
  if (!mask) {
    int sum = 0, h[16][16] = {};
    for (int i = 0; i < n; i++) {
      int M = N & ~(O[i] | I[i] | (1 << i));
      int b = 0;
      for (int m = M; m; m &= m - 1)
        b += pc(O[i] & ~L[i][__builtin_ctz(m)]);
      for (int a = O[i]; a; a &= a - 1) {
        int y = __builtin_ctz(a), A = M & L[i][y], r = 0;
        for (int m = A; m; m &= m - 1)
          r += pc(A & L[y][__builtin_ctz(m)]);
        h[i][y] = r;
      }
      sum += 3 * b - pc(M) * (pc(M) - 1);
    }
    for (int a = 0; a < n; a++)
      for (int b = a + 1; b < n; b++)
        for (int c = b + 1; c < n; c++) {
          if (!(L[a][b] >> c & 1))
            continue;
          if (max({abs(3 * pc(I[a]) - n), abs(3 * pc(I[b]) - n),
                   abs(3 * pc(I[c]) - n)}) >= 3)
            continue;
          int t = (1 << a) | (1 << b) | (1 << c);
          bool ok = true;
          for (int x = 0; x < n; x++)
            if (pc(O[x] & t) != 1 ||
                n - pc(O[x]) - 1 - pc(L[x][__builtin_ctz(O[x] & t)]) > 1)
              ok = false;
          if (!ok)
            continue;
          int d = sum;
          for (int x = 0; x < n; x++)
            d += max({h[x][a], h[x][b], h[x][c]});
          if (d >= 0)
            return true;
        }
    return false;
  }
  int best = INT_MAX, x = -1;
  for (int i = 0; i < n; i++)
    if (mask >> i & 1) {
      int d = 0;
      for (int a : sets[i])
        d += !(a & I[i]);
      if (!d)
        return false;
      if (d < best)
        best = d, x = i;
    }
  for (int a : sets[x])
    if (!(a & I[x])) {
      O[x] = a;
      for (int j = 0; j < n; j++)
        if (a >> j & 1)
          I[j] |= 1 << x;
      if (dfs(mask ^ (1 << x)))
        return true;
      for (int j = 0; j < n; j++)
        if (a >> j & 1)
          I[j] ^= 1 << x;
    }
  return false;
}
int main() {
  for (n = 3; n <= 13; n++) {
    N = (1 << n) - 1;
    ifstream in(to_string(n) + ".dat");
    assert(in);
    string s;
    int idx = 0;
    while (getline(in, s)) {
      memset(L, 0, sizeof L);
      memset(I, 0, sizeof I);
      istringstream is(s);
      string w;
      while (is >> w) {
        sort(w.begin(), w.end());
        do {
          auto v = [&](int k) { return stoi(w.substr(k, 1), 0, 16); };
          L[v(0)][v(1)] |= 1 << v(2);
        } while (next_permutation(w.begin(), w.end()));
      }
      for (int i = 0; i < n; i++) {
        sets[i].clear();
        for (int a = 1; a <= N; a++)
          if (!(a >> i & 1) && abs(3 * pc(a) - n) < 3) {
            bool ok = true;
            for (int j = 0; j < n; j++)
              if (a >> j & 1)
                if (a & L[i][j]) {
                  ok = false;
                  break;
                }
            if (ok)
              sets[i].push_back(a);
          }
        stable_sort(sets[i].begin(), sets[i].end(),
                    [](int a, int b) { return pc(a) > pc(b); });
      }
      cout << n << " " << idx++;
      if (!dfs(N)) return 1;
      for (int i = 0; i < n; i++)
        cout << " " << O[i];
      cout << endl;
    }
  }
}
