// Each input line lists faces in the compensation catalogue, vertices in hex.
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
using Cut = array<int, 3>;
int main() {
  cout << "n index total worst worst_at_min_total A B C\n";
  for (int n = 3; n <= 13; n++) {
    int N = 1 << n, k = n / 3;
    vector<Cut> cuts;
    // Sort equal-sized classes by mask.
    for (int a = 1; a < N; a++)
      if (__builtin_popcount(a) == k) {
        int t = N - 1 - a;
        for (int b = t; b; b = (b - 1) & t)
          if (__builtin_popcount(b) == k + (n % 3 == 2)) {
            int c = t - b;
            if ((n % 3 == 2 || a < b) && (n % 3 == 1 || b < c))
              cuts.push_back({a, b, c});
          }
      }
    int index = 0;
    ifstream f(to_string(n) + ".dat");
    assert(f);
    string s;
    while (getline(f, s)) {
      int h[13][13]{};
      stringstream in(s);
      while (in >> s) {
        sort(s.begin(), s.end());
        do {
          h[stoi(s.substr(0, 1), nullptr, 16)]
           [stoi(s.substr(1, 1), nullptr, 16)] |=
              1 << stoi(s.substr(2, 1), nullptr, 16);
        } while (next_permutation(s.begin(), s.end()));
      }
      pair<int, int> best{1000, 1000};
      int w = 1000;
      Cut witness{};
      for (auto cut : cuts) {
        int loss = 0, worst = 0;
        for (int p = 0; p < 3; p++) {
          int a = cut[p], b = cut[(p + 1) % 3];
          for (int i = a; i; i &= i - 1)
            for (int j = b; j; j &= j - 1) {
              int x = __builtin_ctz(i), y = __builtin_ctz(j);
              int v = min(__builtin_popcount(a & ~h[x][y]),
                          __builtin_popcount(b & ~h[x][y])) -
                      1;
              loss += v;
              worst = max(worst, v);
            }
        }
        if (make_pair(loss, worst) < best) {
          best = {loss, worst};
          witness = cut;
        }
        w = min(w, worst);
      }
      cout << n << " " << index++ << " " << best.first << " " << w << " "
           << best.second;
      for (int mask : witness)
        cout << " " << mask;
      cout << "\n";
    }
  }
}
