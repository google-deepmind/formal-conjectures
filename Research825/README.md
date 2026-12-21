# Formal Conjectures · 825 statements

A research notebook and standalone Lean project for 825 statements from 12 collections. The row IDs follow the original export in order, starting at 001. Each record links to [the source revision](https://github.com/google-deepmind/formal-conjectures/tree/91804c04e56b45f7b1a8c398737b9df77a3118d8). The label `research open` records what the source said at that revision. Some questions already have published answers.

**Start with [results](RESULTS.md), [the index of all 825 declarations](index.csv), or [the verification log](checks/replay.log).** The index distinguishes proofs on paper, finite computations, standalone Lean checks, implications depending on external work and pending questions. A link to a pull request is a lead for review. It does not attest to correctness or acceptance.

## Progress on 21 December 2026

**168 proposed answers** comprise 133 affirmative answers and 35 counterexamples or other negative answers. They include previously published work, reconstructions, and computations. Another 529 statements have partial results or first-pass notes. The remaining 128 are pending. All twelve collections now have evidence for at least one entry. No claim is made that the 825 questions have been solved or that these arguments have been certified in the upstream Mathlib project.

- [Batch 121 · Whitehead groups, Wieferich and Mirimanoff primes](batches/121/README.md) Five partial results including a support criterion and joint limit laws for counts at adjacent bases.
- [Batch 120 · Vizing, Lucas traces and weighing matrices](batches/120/README.md) Five partial results including simultaneous local prescriptions in varying quadratic fields and an orbit construction at order 172.
- [Batch 119 · Twin primes, union closure, aliquot sums and Vaught](batches/119/README.md) Five partial results including a three-prime obstruction and the distinction between the cardinal and perfect-set formulations of Vaught.
- [Batch 118 · Sine, Catalan, Euler–Gompertz, gamma and Tuza](batches/118/README.md) Three reported external positive answers and two partial results. The latter include an exact denominator exclusion for Euler–Gompertz and a sufficient packing criterion for Tuza.
- [Batch 117 · Right-associated π towers and logarithms](batches/117/README.md) External Schanuel consequences for four tower-related statements and log(log 2), with independent rational enclosures.
- [Batch 116 · Five powers from one independent tuple](batches/116/README.md) External Schanuel consequences for five real powers, including a direct external Lean result for exp(e).
- [Batch 115 · Localization, Toronto spaces, total colouring and transcendence](batches/115/README.md) One external negative answer for weak F-regularity, two external affirmative answers from a joint independence theorem, and partial topology and colouring results.
- [Batch 114 · Tarski, taxicab minima and Thabit primes](batches/114/README.md) An external answer to Tarski's question, a threshold equivalence and primitive multiplicity bounds for fifth powers, and obstructions to fixed-prime arguments for Thabit numbers.
- [Batch 113 · Stern witnesses, tournaments and divisor sums](batches/113/README.md) A reported external Lean proof for Sumner's conjecture, obstructions to short Stern searches, local solubility for three cubes and two exclusions for (2,5)-perfect numbers.
- [Batch 112 · Circle packing, radical comparisons, stable fields and Steiner systems](batches/112/README.md) One external packing value and four partial results.
- [Batch 111 · Friendly numbers, sparse rulers and packing](batches/111/README.md) Two external exact values for squares and three partial results.
- [Batch 110 · Skewes, small modules, Smith pairs, snakes and friends](batches/110/README.md) One external negative manuscript and four partial results.
- [Batch 109 · Sierpiński numbers, Singmaster and Skewes](batches/109/README.md) Five partial results including a period obstruction and a conditional interval exclusion.
- [Batch 108 · Neighborhoods, integer roots, tournaments and unit fractions](batches/108/README.md) One external affirmative result and four partial results.
- [Batch 107 · Walks, Selfridge and Serre](batches/107/README.md) Two external affirmative answers at manuscript level and three partial results.
- [Batch 106 · Self-avoiding walks](batches/106/README.md) Five partial results including a dimension polynomial, a finite character sum and three amplitude tests.
- [Batch 105 · Maximizers, Schanuel, prime values and addition chains](batches/105/README.md) One refuted formulation, two externally answered questions and two partial results.
- [Batch 104 · Transcendence, bases, increments and squares](batches/104/README.md) Two external affirmative answers and three partial results.
- [Batch 103 · Resolution and odd zeta values](batches/103/README.md) Five externally sourced affirmative answers and a separate update for ID 301.
- [Batch 102 · Square distances, graph reconstruction and prime sieves](batches/102/README.md) Five partial results including a denominator-free exclusion and two reconstruction criteria.
- [Batch 101 · Prime patterns and rigidity of Ramsey graphs](batches/101/README.md) Five partial results including 15-edit and 20-edit lower bounds for restricted Ramsey searches.
- [Batch 100 · Composite primorial neighbours, Property B and Proth primes](batches/100/README.md) Five partial results including a sign decomposition and a bound on passing bases for semiprime Euclid numbers.
- [Batch 099 · Four-pair correspondence and four prime questions](batches/099/README.md) External negative answer for 546 and four partial results on prime patterns.
- [Batch 098 · Perfect numbers, Pierpont primes, tetrahedral sums and three tiles](batches/098/README.md) Five partial results including a local covering theorem and a sharp witness bound on a restricted domain.
- [Batch 097 · Palindromic and Pell primes, graph pebbling and perfect numbers](batches/097/README.md) External negative answer for 537 and four partial results. A separate parameter calculation for the edge construction remains conditional.
- [Batch 096 · Digits of π and primes near squares](batches/096/README.md) A collision criterion for decimal normality, a short-window obstruction near squares and a bound on exceptional windows. All five targets remain open here.
- [Batch 095 · Mahler measures, differential operators, loops and p-groups](batches/095/README.md) Four partial advances and one external affirmative answer reported in preprints for 530.
- [Batch 094 · Pair correlation, worm covers and Mahler measures](batches/094/README.md) Five partial results, including a one-sided reduction under RH and a sharp dilation certificate for one polygonal worm.
- [Batch 093 · Mersenne counts, pursuit games and minimal primes](batches/093/README.md) Five partial results, including a weighted obstruction for base 17.
- [Batch 092 · Prime gap records, Smale's mean value problem and Mersenne primes](batches/092/README.md) External negative answer for 512 verified in Lean, with four partial results.
- [Batch 091 · Hyperbolicity, boundary area, Markov triples and maximal gaps](batches/091/README.md) Five partial results including explicit area bounds and a continued-fraction algorithm for recovering Markov triples from the maximum.
- [Batch 090 · Semimagic cubes, Mahler and complex dynamics](batches/090/README.md) Five partial results, including a parity refinement of a spread bound and a quantitative odd-degree radial cutoff.
- [Batch 089 · Hamiltonian paths and cycles, reverse-and-add and square entries](batches/089/README.md) Five partial results including a delay estimate and a prime-power obstruction for the center of a magic square.
- [Batch 088 · Littlewood, local uniformization, log-rank and lonely runners](batches/088/README.md) Five partial results. A strict five-eighths row threshold limits the number of distinct columns to rank plus two. For p = 3, the capped Littlewood constant at M = 28 is 3892/29525.
- [Batch 087 · Lemoine, linear forests and torus actions](batches/087/README.md) Four partial results and an external negative answer. OpenAI's cancellation theorem yields a nonlinearizable action for every dimension at least five.
- [Batch 086 · Prime gaps, Mahler measure, totients and normal subgroups](batches/086/README.md) Five partial results. The combined resultant and sign tests put all 182 eligible small polynomials above 7/6. The affine group family has exactly two possible orders.
- [Batch 085 · Keith numbers, class numbers, power sums and prime gaps](batches/085/README.md) Five partial results. A paper counting argument implies that the reciprocal series of Keith numbers converges in every fixed base. Infinitude in base ten remains unresolved.
- [Batch 084 · Euler's constant through Kakeya](batches/084/README.md) Fang and Bell refute the two-sided Jacobson statement. The released OpenAI Kakeya result covers n ≥ 2. Three questions remain partial, including a computer-assisted period bound of 176,251 for nontrivial Juggler cycles.
- [Batch 083 · Five irrationality questions](batches/083/README.md) Five affirmative consequences of external work by OpenAI. A joint argument gives algebraic independence assuming the released Schanuel bound.
- [Batch 082 · Partial batch reconciliation](batches/082/README.md) Four earlier reviews reconciled. The deferred ID remains unreviewed and this batch does not count as complete.
- [Batch 081 · Hyperperfect numbers and inscribed quadrilaterals](batches/081/README.md) Five partial results. Lean verifies that the two universal hyperperfect conjectures are incompatible and that universal existence implies infinitude. Two geometric arguments give sufficient conditions for inscribed squares and rectangles.
- [Batch 080 · Weak Hall, Hardy–Littlewood and Hasse–Weil](batches/080/README.md) Five partial results. A fixed dense prime pattern is excluded up to 2·10²⁷⁸. Two Lean lemmas compare the continuation predicates.
- [Batch 079 · Weak Grimm, Gyárfás–Sumner, Hadamard, Hajós and strong Hall](batches/079/README.md) One external affirmative for Gyárfás–Sumner. Four partial results include a cycle blow-up proof for the two Hajós thresholds and a near-square bound for Hall.
- [Batch 078 · Goodman through Grimm](batches/078/README.md) Five partial results including a nested rational family for Goodman and a square-base exclusion for repunit collisions.
- [Batch 077 · Spectral fibers, group growth, circle error and prime differences](batches/077/README.md) Five partial results, including a common-fiber criterion and a finite Gilbreath certificate.
- [Batch 076 · Prime gaps, Cookson Hills and Fröberg witnesses](batches/076/README.md) One external affirmative with a Lean transfer. Four partial results include a conditional restriction at primorials and characteristic-free Hilbert series examples.
- [Batch 075 · Fermat–Catalan, Fibonacci primes and subgroup intervals](batches/075/README.md) Three external answers across two mathematical results. Both Fibonacci targets remain partial.
- [Batch 074 · Feit–Thompson and Fermat numbers](batches/074/README.md) A lift obstruction, a conditional exponent bound, two counting criteria and a square-divisor test. All five targets remain open here.
- [Batch 073 · Two external proofs and three arithmetic tests](batches/073/README.md) OpenAI supplies both exponentials proofs. The third cuboid, sixth powers and factorial primes have partial results.
- [Batch 072 · Square factors and cuboid constraints](batches/072/README.md) Checked a shortest-edge bound, prime-square columns and a quintic sieve. ID 414 has an external proof claim.
- [Batch 071 · Powers, distances and harmonic numerators](batches/071/README.md) Desai gives an external negative answer for 406. The remaining four questions have partial results.
- [Batch 070 · Exact rank, divisibility and emirps](batches/070/README.md) tests three arithmetic rank deductions, two sequences on 37a1 and a decimal reversal sieve.
- [Batch 069 · High ranks and local independence certificates](batches/069/README.md) checks the rank-32 witness and studies exact rank on ICARM 302.
- [Batch 068 · Prime distribution and elliptic curve ranks](batches/068/README.md) tests trimmed discrepancy, transfers external twist densities and certifies a rank lower bound.
- [Batch 067 · Prime pairs, Diophantine tuples, divisor sums and discrete logarithms](batches/067/README.md) examines extension obstructions and maximal windows and updates the review for ID 671.
- [Batch 066 · Finite simple groups and linear prime patterns](batches/066/README.md) tests word constructions, admissible forms and prescribed prime pairs.
- [Batch 065 · Dedekind residues, zeta zeros, Descartes numbers, determinants and diameters](batches/065/README.md) uses external RH at 376 and gives four partial results.
- [Batch 064 · Prime-gap records and Dedekind numbers](batches/064/README.md) separates four prime-gap statements and counts weighted monotone functions.
- [Batch 063 · Randomized computation, Tunnell, linear extensions and Conway](batches/063/README.md) tests a restricted sampler, constructs rational triangles and derives local graph constraints.
- [Batch 062 · Collatz cycles, Alaoglu–Erdős and NP complements](batches/062/README.md) records two external deductions and tests a conditional exclusion for 101 minima.
- [Batch 061 · Liouville correlations, class groups and Collatz](batches/061/README.md) studies moment obstructions and proves a forward descent on an infinite progression.
- [Batch 060 · Pillai, Lebesgue–Nagell, Černý and prime races](batches/060/README.md) records the external Pillai proof and a formal low-height exclusion.
- [Batch 059 · Five squares, prime values, Busy Beaver, Butson and totients](batches/059/README.md) proves a divisibility restriction and tests five necessary or sufficient conditions.
- [Batch 058 · Brauer, Brennan, Brocard and Büchi](batches/058/README.md) records the external Brennan bound and tests four other statements.
- [Batch 057 · Homogeneity, Landau, Bochner–Riesz and Borsuk](batches/057/README.md) tests dimension and radius obstructions and records two external multiplier estimates.
- [Batch 056 · Perfect matching covers and betrothed pairs](batches/056/README.md) tests three graph reductions and two unrestricted-exponent searches.
- [Batch 055 · Balanced primes, Bateman–Horn, Beal and Beck–Fiala](batches/055/README.md) tests prime patterns and local products and records two external results.
- [Batch 054 · Eventual Andrica and four Artin statements](batches/054/README.md) examines cubic windows and four deductions from external ERH and conditional results.
- [Batch 053 · Amicable numbers, Andrews–Curtis and Andrica](batches/053/README.md) tests three amicable pair restrictions, multiplication costs and prime gaps.
- [Batch 052 · Cyclicity, normality, almost perfect numbers and Oberwolfach](batches/052/README.md) tests a degree-seven obstruction, two normality criteria, divisor bounds and cycle lifts.
- [Batch 051 · Agoh–Giuga, Agrawal and Albert cyclicity](batches/051/README.md) tests two prime characterizations and reduces cyclicity to characteristic zero.
- [Batch 050 · Countable chain condition, zeta values and abc](batches/050/README.md) records three external abc answers, a topological obstruction and exact finite searches.
- [Batch 049 · Serre uniformity, matrix orbits and weak bases](batches/049/README.md) transfers one external result, bounds spectral displacement and tests compactness obstructions.
- [Batch 048 · Dirichlet zeros and Ringel decompositions](batches/048/README.md) records two external answers, two analytic criteria and a cyclic construction.
- [Batch 047 · Higher zeta moments and zero counts](batches/047/README.md) bounds a projection method, computes Euler factors and separates multiplicity from location.
- [Batch 046 · Verifier pairs, Reed coloring and zeta moments](batches/046/README.md) checks two complexity criteria, a compactness argument, coloring extensions and sparse moment tests.
- [Batch 045 · Sums of squares, prime tuples and total search](batches/045/README.md) studies quartic representations, prime patterns and simultaneous failures of candidate reductions.
- [Batch 044 · Planes, Latin tableaux, nonnegative sums and partition parity](batches/044/README.md) examines the full MMS preprints and two parity obstructions.
- [Batch 043 · First gcd growth and Latin squares](batches/043/README.md) examines a shifted sieve, finite symmetries, resilient lifts and projection bounds.
- [Batch 042 · Square classes, tree shifts and left factorials](batches/042/README.md) tests two field dimensions, pendant trees and prime-power obstructions.
- [Batch 041 · Strict hot spots, stable matchings and quadratic forms](batches/041/README.md) checks mixed matchings, a recurrence enclosure and two arithmetic obstructions.
- [Batch 040 · Homogeneous compacta, monolithic trees and hot spots](batches/040/README.md) examines a prior refutation, a planar preprint and three topological obstructions.
- [Batch 039 · Gaifman, Giuga, Hartshorne and homogeneous spaces](batches/039/README.md) proves restricted lifts, arithmetic tests and a topological obstruction.
- [Batch 038 · Twin centers, ideals, graph energy, group schemes and fusible numbers](batches/038/README.md) studies four partial results and one external algorithmic answer.
- [Batch 037 · Directional limits and disjoint pairs](batches/037/README.md) tests higher-dimensional rigidity, error amplification and binary covers.
- [Batch 036 · Finite groups, lattice triangles and De Giorgi](batches/036/README.md) compares two external answers and proves three partial reductions.
- [Batch 035 · Five problems from papers](batches/035/README.md) covers graph packing, burning, cardinality, Casas–Alvero and Catch-Up.
- [Batch 034 · Symbol length, convex grids and Auslander–Reiten](batches/034/README.md) covers the degree-two conjecture, convex shattering and two Ext questions.
- [Batch 033 · Rule 30, decimal primes and symbol length](batches/033/README.md) examines center bias, composite blocks and three Milnor K-theory questions.
- [Batch 032 · Prefix counts, inverse orbits and graph cuts](batches/032/README.md) covers three Beaver Math Olympiad statements, Fleischner and Rule 30.
- [Batch 031 · Quantum problems and Beaver recurrences](batches/031/README.md) tests three quantum problems and two restrictions on inductive invariants.
- [Batch 030 · Five AME tests](batches/030/README.md) excludes ternary Golay support with arbitrary phases and constrains coupled constructions.
- [Batch 029 · SIC multiplicities and AME supports](batches/029/README.md) combines frame moments, conditional projections, shadow bounds and local error spaces.
- [Batch 028 · SIC triple phases](batches/028/README.md) bounds the number of triples with phase outside the cube roots of unity.
- [Batch 027 · SICs and sparse coordinates](batches/027/README.md) tests simultaneous row saturation and the variance of column intersections.
- [Batch 026 · Spheres, complexity, zeta and quantum states](batches/026/README.md) compares two external results and tests three partial reductions.
- [Batch 025 · Green 100 and BSD](batches/025/README.md) examines the Higman group and four Birch and Swinnerton-Dyer statements.
- [Batch 024 · Green 97–100](batches/024/README.md) studies ordinary and toroidal queens, a degree adjustment and a soficity obstruction.
- [Batch 023 · Green 87–96](batches/023/README.md) studies invariant sets, comparable triples, traces and two Sidon problems.
- [Batch 022 · Green 78–87](batches/022/README.md) covers rotation fibres, cosine zeros, ultraflat signs, arc load and invariant sets.
- [Batch 021 · Green 75–76](batches/021/README.md) covers line imbalance and a conditional sampling bound for weak rectangle nets.
- [Batch 020 · Green 72–74](batches/020/README.md) treats grid extensions, coplanar pentagons and five-point avoidance through dimension 200 for the exponent test.
- [Batch 019 · Green 69, 70 and 72](batches/019/README.md) covers recent proofs on cubic curves and visibility, and finite grid constraints.
- [Batch 018 · Green 68](batches/018/README.md) studies conic intersections, degree obstructions, four-dimensional caps and blocking sets.
- [Batch 017 · Green 64–67](batches/017/README.md) examines two external transfers, short gaps and strict polynomial Waring order.
- [Batch 016 · Green 58–62](batches/016/README.md) tracks an external smooth-sum result and four partial arguments on primes and squares.
- [Batch 015 · Green 51–53 and 56](batches/015/README.md) gives an exact evaluation rule for binary sumsets and a written counterexample to the prime-uniform Gowers assertion.
- [Batch 014 · Green 45–47 and 50](batches/014/README.md) covers sieve capacity, weighted packings, quadratic exceptions and tenfold sums.
- [Remaining first-round groups as of batch 013](batches/round1/README.md) includes source checks and public PR leads. Follow the [live queue](batches/state.json) for the next group.
- [Batch 013 · Green 43 and 44](batches/013/README.md) gives four partial results on dilations and residue unions and a standalone Lean counterexample to Green 44.
- [Batch 012 · Green 40, 41 and 43](batches/012/README.md) gives a pyjama decision procedure, two external bounds and partial results on covering codes and sieves.
- [Batch 011 · Green 39–40](batches/011/README.md) records five partial results on random translates and binary covering codes, with six Lean multiplicity checks.
- [Batch 010 · Green 37–39](batches/010/README.md) gives two finite formulas for progression covers, seven Lean lemmas and partial results on arithmetic Kakeya, cycle codes and translates.
- [Batch 009 · Green 32, 33, 36 and 37](batches/009/README.md) records two external negative answers, an exact progression-cover algorithm and partial results on dilates and cyclic bases.
- [Batch 008 · Green 31 and 32](batches/008/README.md) gives a nearby-modulus obstruction, a Sidon lift and bounds for rulers, codes and gaps in dilates.
- [Batch 007 · Green 27, 28, 29 and 31](batches/007/README.md) studies sumsets, uniform convolutions, approximate groups and Sidon gaps. Lean checks the mirrored coefficient induction and the cyclic cut.
- [Batch 006 · Green 24–26](batches/006/README.md) covers determinant compression, a profile inequality, restricted sums and cube coverage.
- [Batch 005 · Green 18, 21 and 22](batches/005/README.md) contains a conditional Lean transfer of the Rado obstruction to prime moduli, a sum-product bound and partial results on corners and colorings.
- [All 825 source declarations](batches/reconciliation/README.md) were compared with an updated upstream revision. [079](batches/reconciliation/079.md) has an external proof.
- [Batch 004 · Green 14, 16 and 17](batches/004/README.md) includes a parity proof for [restricted progression counting above density 371/675](batches/004/024.md), exact small dimensions, a weighted construction and finite exclusions.
- [720 · Ternary powers](batches/reconciliation/720.md) extends the concurrent sieve with a finite suffix check.
- [Batch 003 · Green 14](batches/003/README.md) verifies five lower bounds for W(3,r), r = 23 through 27. It also excludes nearby counterexamples and proves a conditional reflection lemma. All five equalities remain unresolved here.
- [Batch 002 · Green 13 and 14](batches/002/README.md) records four external answers. [Row 014](batches/002/014.md) gives a Lean lower bound and finite restrictions on any counterexample at length 464.
- [Batch 001 · Green 7, 9, 12 and 13](batches/001/README.md) contains five records, two external answers and three partial results. The [queue](batches/state.json) tracks the next five IDs. [DeepMind PR 10592](https://github.com/google-deepmind/formal-conjectures/pull/10592) proposes the reference for Green 13.
- [209 · Finite magma](Research/work-algebra/proof/README.md) gives a separate Lean certificate for the order-377 example of lukasimons. The [Lean 4.35.0 submission branch](https://github.com/AItoBit/Formal-Conjectures-825/tree/fa808f5afb89ff3f586fc25fbef218e385816383) passed the [full mechanical preflight](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/49497794195). The [report excerpt](checks/palomar209.json) records acceptance by Lean, con-ron and NanoDa. A preflight does not create a registry entry.
- [775 · Group languages](Research/VisiblyPushdown/README.md) includes a complete standalone formal proof by a common suffix and a finite automaton. The same file passed Lean 4.16.0 and 4.35.0.
- [683 · Triangle counts](Research/work-wall/WOW384b.md) proves the bound when there are at least 46 distinct counts. [All 28 graph entries](catalog/WrittenOnTheWallII/README.md) have a proof, example or partial check.
- [Knuth's question](Research/Knuth/README.md) includes all priority profiles through size four. [The arithmetic sum](Research/Theta/README.md) includes all eligible primes through 20,000.

## Repositories

The [main notebook](https://github.com/AItoBit/Formal-Conjectures-825) is mirrored in dedicated research branches of the [Formal Conjectures fork](https://github.com/AItoBit/formal-conjectures/tree/research-825/Research825) and the [math fork](https://github.com/AItoBit/math/tree/research-825/Research825). [DeepMind PR 10579](https://github.com/google-deepmind/formal-conjectures/pull/10579) documents sources for the finite case. The [OpenAI-related branch](https://github.com/AItoBit/math/tree/direct-finiteness-197) contains a separate projection lemma and documentation. These links do not indicate acceptance upstream.

## Collections

| Collection | Statements | With notes or results | Pending |
|---|---:|---:|---:|
| [Green's Open Problems](catalog/GreensOpenProblems/README.md) | 127 | 127 | 0 |
| [Hilbert Problems](catalog/HilbertProblems/README.md) | 2 | 2 | 0 |
| [Kourovka Notebook](catalog/Kourovka/README.md) | 18 | 18 | 0 |
| [LittProblems](catalog/LittProblems/README.md) | 2 | 2 | 0 |
| [MathOverflow](catalog/Mathoverflow/README.md) | 13 | 13 | 0 |
| [Millennium Prize Problems](catalog/Millennium/README.md) | 9 | 9 | 0 |
| [OpenQuantumProblems](catalog/OpenQuantumProblems/README.md) | 32 | 32 | 0 |
| [Other](catalog/Other/README.md) | 16 | 16 | 0 |
| [Papers](catalog/Paper/README.md) | 82 | 82 | 0 |
| [Wikipedia](catalog/Wikipedia/README.md) | 365 | 358 | 7 |
| [Written on the Wall II](catalog/WrittenOnTheWallII/README.md) | 28 | 28 | 0 |
| [arXiv](catalog/Arxiv/README.md) | 131 | 10 | 121 |
| **Total** | **825** | **697** | **128** |

## Reproduce

Install the version of Lean specified in `lean-toolchain`, Python 3.11 or newer and a C++17 compiler. From this directory run

```sh
lake build
python3 check_index.py
sh verify.sh
```

The main standalone project uses only Lean 4.16.0 and its bundled libraries. The table certificate for entry 209 takes several minutes on a clean build. The scripts use the Python standard library, SymPy (tested with 1.14.0 for batch 031), a C++ compiler, sha256sum and POSIX shell tools. Keep Python assertions enabled. [Named audit reports](checks/) record axiom dependencies and source digests. The Lean files in the build contain no proof placeholders or added axioms. The upstream project uses Lean 4.34.1 with Mathlib. It was not built here. The optional example connecting the finite magma to the upstream namespace is outside this build.

## Reading the index

- **lean-positive** means a proof in standalone Lean with separately defined structures. The correspondence to the upstream representation is explained in the notes.
- **external-positive** identifies a separate proof with a matching target that has not been rebuilt here.
- **lean-negative** gives a kernel-checked counterexample to the universal finite-cardinality formulation.
- **specialized-negative** gives a Lean counterexample at fixed parameters and a written reduction from the source question.
- **written-positive** and **written-negative** indicate written mathematical arguments. Some components are separately verified.
- **finite-negative** uses exhaustive finite computation with a proof explaining the search.
- **external-negative** uses a result reported by an external source and a local deduction. See each note for the review and verification status.
- **first-pass** and **partial** record reductions, tests, special cases or obstacles. **pending** means no conclusion has been established in this project.

The [independent report](Research/work-referee/README.md) examines eleven of the cases. The bibliography and PR cross-check are selective. No systematic full-text review of 100 papers has been completed. The upstream tags and numerical IDs should be kept separate when comparing with a later export.

[Sources and license notices](NOTICE.md)
