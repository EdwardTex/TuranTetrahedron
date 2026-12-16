#include <bits/stdc++.h>
using namespace std;
int ban, n, N, L[16][16], O[16], I[16];
vector<int> sets[16];
int pc(int a) { return __builtin_popcount(a); }
bool dfs(int mask) {
  // Only leaves may be skipped. A root is still tested when it is the skipped vertex.
  int to = (N ^ mask) & ~ban;
  for(int vs=N^mask;vs;vs&=vs-1) {
    int x=__builtin_ctz(vs);
    int M=to & ~(I[x]|(1<<x));
    for(int ys=M;ys;ys&=ys-1) {
      int y=__builtin_ctz(ys);
      for(int zs=M&L[x][y];zs;zs&=zs-1){
        int z=__builtin_ctz(zs);
        int us=M&L[x][y]&L[x][z];
        if(us)return false;
      }
    }
  }
  if(!mask)return true;
  // Branch on a vertex with fewest currently compatible outgoing sets.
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
          if (!(a >> i & 1) && abs(3*pc(a)-n)<3) {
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
      ban=0;
      if (!dfs(N)) {
        int a=-1;
        for (int u=0;u<n;u++) {
          ban=1<<u;
          if (dfs(N)) {a=u;break;}
        }
        if (a<0) return 1;
      }
      cout << " " <<ban;
      for (int i = 0; i < n; i++)
        cout << " " << O[i];
      cout << endl;
    }
  }
}
