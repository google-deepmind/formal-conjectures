# 707 · Disjoint Golomb rulers

**Result.** The universal statement is false. This reproduces a known counterexample from [PR 9022](https://github.com/google-deepmind/formal-conjectures/pull/9022) and its [proof repository](https://github.com/shubhamphal/disjoint-golomb-rulers/tree/c7df4fb2d6af9b8b22d63577065eb4e2b9681d49). The original questions are in [arXiv 1405.4535](https://arxiv.org/abs/1405.4535) and [arXiv 2409.14409](https://arxiv.org/abs/2409.14409). The particular [Lean statement](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/Arxiv/1405.4535/DisjointGolombRulers.lean) quantifies over positive marks and uses a least interval size.

A ruler consists of nine distinct marks with all 36 positive pair differences distinct. This is equivalent to the Sidon property. An equality of two distinct positive differences rearranges into an equality of two pair sums with different unordered pairs. Conversely, for two different unordered pairs with the same sum, write them in increasing order and subtract their unequal smaller entries to obtain a repeated positive difference. This includes pairs with equal entries on one side of the sum identity.

The interval [1,46] contains the disjoint rulers {1,4,10,18,20,33,40,44,45} and {2,3,7,14,27,29,37,43,46}. Two separate exact searches produced the following counts.

| Set of available marks | Nine-mark rulers | Unordered disjoint pairs |
|---|---:|---:|
| [1,45] | 2 | 0 |
| [1,46] | 12 | 1 |
| [1,47] excluding 2 | 13 | 0 |

An interval [1,M] of any smaller positive size is contained in [1,45], so the least size for two rulers is 46. The third set also contains 46 positive integers but admits no required pair. This refutes the original claim with I = 2 and J = 9.

The C++ search extends each strictly increasing prefix by every larger mark up to 47, discarding a prefix only if a difference repeats. All new differences are distinct from each other as the preceding marks are distinct. Every admissible final list has an admissible prefix at every stage, so the search is exhaustive. A 64-bit bitset represents membership for checking intersections of all pairs. There are exactly 30 individual rulers in [1,47].

The Python search starts at 0 and translates each finished ruler in all possible ways. If k marks remain, their consecutive gaps must be distinct positive integers absent from the existing difference set. The sum of the k smallest available gaps gives a lower bound for the additional length. This justifies both the pruning rule and the upper bound on the next mark. The final tests directly check the 36 differences and all pairs of disjoint rulers.

## Replay

~~~sh
python3 golomb707.py
g++ -std=c++17 -O3 -Wall -Wextra -pedantic crosscheck.cpp -o check707
./check707
~~~

Both programs were run locally. Neither invokes a solver or uses precomputed results from another verifier. No local Lean compilation of this problem is claimed.
