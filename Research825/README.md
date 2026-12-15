# Formal Conjectures · 825 statements

A research notebook and standalone Lean project for 825 statements from 12 collections. The row IDs follow the original export in order, starting at 001. Each record links to [the source revision](https://github.com/google-deepmind/formal-conjectures/tree/91804c04e56b45f7b1a8c398737b9df77a3118d8). The label `research open` records what the source said at that revision. Some questions already have published answers.

**Start with [results](RESULTS.md), [the index of all 825 declarations](index.csv), or [the verification log](checks/replay.log).** The index distinguishes proofs on paper, finite computations, standalone Lean checks, implications depending on external work and pending questions. A link to a pull request is a lead for review. It does not attest to correctness or acceptance.

## Progress on 15 December 2026

Twenty entries have a proposed mathematical answer in this notebook. Eight are affirmative and twelve are negative. These include previously known answers. Another 35 have partial results or first-pass notes, and 770 remain pending. The 20 answers have varying levels of verification. No entry is presented as newly certified in the upstream Mathlib build.

## Collections

| Collection | Statements | With notes or results | Pending |
|---|---:|---:|---:|
| [Green's Open Problems](catalog/GreensOpenProblems/README.md) | 127 | 5 | 122 |
| [Hilbert Problems](catalog/HilbertProblems/README.md) | 2 | 0 | 2 |
| [Kourovka Notebook](catalog/Kourovka/README.md) | 18 | 18 | 0 |
| [LittProblems](catalog/LittProblems/README.md) | 2 | 0 | 2 |
| [MathOverflow](catalog/Mathoverflow/README.md) | 13 | 13 | 0 |
| [Millennium Prize Problems](catalog/Millennium/README.md) | 9 | 0 | 9 |
| [OpenQuantumProblems](catalog/OpenQuantumProblems/README.md) | 32 | 0 | 32 |
| [Other](catalog/Other/README.md) | 16 | 1 | 15 |
| [Papers](catalog/Paper/README.md) | 82 | 0 | 82 |
| [Wikipedia](catalog/Wikipedia/README.md) | 365 | 1 | 364 |
| [Written on the Wall II](catalog/WrittenOnTheWallII/README.md) | 28 | 14 | 14 |
| [arXiv](catalog/Arxiv/README.md) | 131 | 3 | 128 |
| **Total** | **825** | **55** | **770** |

## Reproduce

Install the version of Lean specified in `lean-toolchain`, Python 3.11 or newer and a C++17 compiler. From this directory run

```sh
lake build
python3 check_index.py
sh verify.sh
```

The standalone project uses only Lean 4.16.0 and its bundled libraries. The table certificate for entry 209 takes several minutes on a clean build. The scripts use the Python standard library, a C++ compiler, sha256sum and POSIX shell tools. Keep Python assertions enabled. [Named audit reports](checks/) record axiom dependencies and source digests. The Lean files in the build contain no proof placeholders or added axioms. The upstream project uses Lean 4.34.1 with Mathlib. It was not built here. The optional example connecting the finite magma to the upstream namespace is outside this build.

## Reading the index

- **lean-negative** gives a kernel-checked counterexample to the universal finite-cardinality formulation.
- **specialized-negative** gives a Lean counterexample at fixed parameters and a written reduction from the source question.
- **written-positive** and **written-negative** indicate written mathematical arguments. Some components are separately verified.
- **finite-negative** uses exhaustive finite computation with a proof explaining the search.
- **external-negative** uses a theorem from the literature and a local proof of the deduction.
- **first-pass** and **partial** record reductions, tests, special cases or obstacles. **pending** means no conclusion has been established in this project.

The [independent report](Research/work-referee/README.md) examines eleven of the cases. The bibliography and PR cross-check are selective. No systematic full-text review of 100 papers has been completed. The upstream tags and numerical IDs should be kept separate when comparing with a later export.

[Sources and license notices](NOTICE.md)
