// Exhaustive unpruned cross-check independent of the normalized Python search.
#include <cstdint>
#include <iostream>
#include <vector>

using Mask = std::uint64_t;
std::vector<Mask> found;
int mark[9];
bool distance_used[47];

void search(int i, int start, Mask mask) {
  if (i == 9) {
    found.push_back(mask);
    return;
  }
  for (int j = start; j <= 47; ++j) {
    bool ok = true;
    for (int t = 0; t < i; ++t)
      if (distance_used[j - mark[t]]) { ok = false; break; }
    if (!ok) continue;
    mark[i] = j;
    for (int t = 0; t < i; ++t) distance_used[j - mark[t]] = true;
    search(i + 1, j + 1, mask | (Mask(1) << j));
    for (int t = 0; t < i; ++t) distance_used[j - mark[t]] = false;
  }
}

bool check(Mask forbidden, int count, int pairs) {
  int c = 0, p = 0;
  for (Mask a : found) if (!(a & forbidden)) {
    ++c;
    for (Mask b : found)
      if (a < b && !(b & forbidden) && !(a & b)) ++p;
  }
  std::cout << c << " rulers and " << p << " pairs\n";
  return c == count && p == pairs;
}

int main() {
  search(0, 1, 0);
  return !(found.size() == 30 &&
    check((Mask(1) << 46) | (Mask(1) << 47), 2, 0) &&
    check(Mask(1) << 47, 12, 1) &&
    check(Mask(1) << 2, 13, 0));
}
