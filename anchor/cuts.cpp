// Exhaust every unordered partition of twelve selected vertices into three sets
// of four. r is a rainbow count and e counts pairs completed outside the
// twelve.
#include <algorithm>
#include <cassert>
#include <climits>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
struct Cut {
  int a, b, c, outside;
};
int main() {
  for (int n : {12, 13}) {
    int all = (1 << n) - 1;
    vector<int> sets;
    for (int mask = 0; mask <= all; ++mask)
      if (__builtin_popcount(mask) == 4)
        sets.push_back(mask);
    vector<Cut> cuts;
    for (int a : sets)
      for (int b : sets)
        if (a < b && !(a & b)) {
          int rest = all ^ a ^ b;
          for (int c = rest; c; c = (c - 1) & rest)
            if (c > b && __builtin_popcount(c) == 4)
              cuts.push_back({a, b, c, rest ^ c});
        }
    assert(cuts.size() == 5775u * (n == 12 ? 1 : 13));
    ifstream in(to_string(n) + ".dat");
    string row;
    int minRainbow = INT_MAX, minRaw = INT_MAX, bestH = 0;
    int graphs = 0, low = INT_MAX, high = 0, bestR = 0, bestE = 0, index = 0;
    Cut witness{};
    while (getline(in, row)) {
      int link[13][13]{};
      stringstream s(row);
      string t;
      while (s >> t) {
        sort(t.begin(), t.end());
        do {
          int i = stoi(t.substr(0, 1), nullptr, 16),
              j = stoi(t.substr(1, 1), nullptr, 16),
              k = stoi(t.substr(2, 1), nullptr, 16);
          link[i][j] |= 1 << k;
        } while (next_permutation(t.begin(), t.end()));
      }
      auto count = [&](int a, int b, int c) {
        int z = 0;
        if (c)
          for (int x = a; x; x &= x - 1)
            for (int y = b; y; y &= y - 1)
              z += __builtin_popcount(link[__builtin_ctz(x)][__builtin_ctz(y)] &
                                      c);
        return z;
      };
      int mono[1 << 13]{};
      for (int a : sets)
        mono[a] = count(a, a, a) / 6;
      int minimum = INT_MAX;
      for (auto [a, b, c, d] : cuts) {
        int r = count(a, b, c);
        int e = count(a, b, d) + count(b, c, d) + count(c, a, d);
        int h = mono[a] + mono[b] + mono[c];
        minRaw = min(minRaw, 5 * r + 3 * e);
        minRainbow = min(minRainbow, r);
        int v = 5 * r + 3 * e - 4 * h;
        assert(v > 48);
        if (n == 12)
          assert(r >= 2 * h && r > 16);
        if (v < low) {
          low = v;
          bestH = h;
          bestR = r;
          bestE = e;
          index = graphs;
          witness = {a, b, c, d};
        }
        minimum = min(minimum, v);
      }
      high = max(high, minimum);
      ++graphs;
    }
    assert(graphs == (n == 12 ? 4 : 138));
    cout << "n=" << n << " graphs=" << graphs
         << " partitions=" << cuts.size() * graphs << " minima [" << low << ","
         << high << "] minRaw " << minRaw << " minRainbow " << minRainbow
         << " witness " << index << " counts " << bestR << " " << bestE << " "
         << bestH << " masks " << witness.a << " " << witness.b << " "
         << witness.c << endl;
  }
}
