// Exact optimization of the raw score over assignments constant on each type.
#include <bits/stdc++.h>
using namespace std;
constexpr int n = 11;
const int H[n] = {42, 1925, 234, 981, 1000, 917, 1372, 1086, 1402, 1082, 1986};
bool face(int x, int y, int z) {
  return H[(y + n - x) % n] >> ((z + n - x) % n) & 1;
}
int pc(int x) { return __builtin_popcount(x); }
int R[n][n], gain[n][n], group[n], mask[3], A[3], rows[n], best = INT_MIN;
array<int, n + 3> witness;
long long total;
int minimum = INT_MAX;
array<int, n + 3> minimizer;
vector<array<int, 3>> holes;

// Count distinct missing triples on which the raw inequality loses at least one.
void check_debit() {
  int count = 0;
  for (auto [i,j,k] : holes) {
    auto wedge = [](int x, int y, int z) {
      return ((rows[x] >> y) & (rows[x] >> z) & 1) != 0;
    };
    if (wedge(i,j,k) || wedge(j,k,i) || wedge(k,i,j)) continue;
    if (group[i] == group[j] && group[j] == group[k] &&
        !(((rows[i] >> j) | (rows[j] >> k) | (rows[k] >> i)) & 1)) continue;
    if (++count >= minimum) return;
  }
  minimum = count;
  copy(A, A + 3, minimizer.begin());
  copy(group, group + n, minimizer.begin() + 3);
}
void dfs(int x, int s) {
  if (x == n) {
    ++total;
    check_debit();
    for (int i = 0; i < n; i++)
      for (int u = rows[i]; u; u &= u - 1) {
        int j = __builtin_ctz(u);
        if ((rows[j] >> i) & 1) {
          int same = group[i] == group[j] ? mask[group[i]] : 0;
          s -= pc(same | (rows[i] & rows[j]));
        }
      }
    if (s > best) {
      best = s;
      copy(A, A + 3, witness.begin());
      copy(group, group + n, witness.begin() + 3);
    }
    return;
  }
  for (int i = 0; i < 3; i++) {
    group[x] = i;
    mask[i] |= 1 << x;
    rows[x] = R[x][A[i]];
    dfs(x + 1, s + gain[x][A[i]]);
    mask[i] ^= 1 << x;
  }
}
int main() {
  int p = 0;
  for (int x = 0; x < n; x++)
    for (int y = 0; y < n; y++)
      for (int z = 0; z < n; z++) {
        assert(face(x, y, z) == face(y, z, x) &&
               face(x, y, z) == face(z, y, x));
        if (face(x, y, z)) {
          ++p;
          for (int w = 0; w < n; w++)
            assert(!face(x, y, w) || !face(x, z, w) || !face(y, z, w));
        } else {
          R[x][y] |= 1 << z;
          if (x < y && y < z) holes.push_back({x,y,z});
        }
      }
  for (int x = 0; x < n; x++)
    for (int a = 0; a < n; a++)
      for (int y = 0; y < n; y++)
        for (int z = 0; z < n; z++)
          gain[x][a] += !face(x, y, z) && !face(x, a, y) && !face(x, a, z);
  // Translate the first anchor to zero, then exchange labels 1 and 2 if needed.
  for (A[1] = 0; A[1] < n; A[1]++)
    for (A[2] = A[1]; A[2] < n; A[2]++)
      dfs(0, 0);
  assert(p == 693 && total == 11691702 && best == 120);
  cout << p << " " << total << " " << best << endl;
  for (int i = 0; i < n + 3; ++i)
    cout << (i ? " " : "") << witness[i];
  cout << endl;
  assert(minimum == 10);
  cout << "Minimum missed distinct triples (unordered) " << minimum << endl;
  for (int i = 0; i < n + 3; ++i)
    cout << (i ? " " : "") << minimizer[i];
  cout << endl;
}
