# 250 · Formal core of the prefix construction

[Indexed target](../../catalog/Paper/250.md) · [Lean source](Paths40.lean) · [Written argument](250.md)

The standalone file works over predicates on an arbitrary small type with a reflexive, transitive, total relation. Its nodes consist of a predicate and its greatest element. The test `code A s` requires agreement through that element, inclusive. Since the node contains its maximum, successful tests always end at a member of A.

* `restrictCode`, `common` and `isPath` show that the successful tests form a downward closed chain.
* `recover` reconstructs each predicate by taking the union of its successful tests. Conversely `restore` proves that every downward closed chain is precisely the set of tests passed by its union. This includes the empty chain.
* `indistinguishable` assumes each sequence of indices has a strict upper bound. Given any point and sequence of tests, it constructs a different point with the same test outcomes by toggling one index above every tested maximum. For the written application one takes finite cylinder refinements of countably many open neighborhoods and lists their combined supports, padding with a fixed test if necessary.
* `tracePair` assumes every nonempty subset of indices has a least element. Let F be any family of sample points indexed by D. For any test s whose trace contains d, choose a test t of least height among tests containing d that omit some sample of s. Let e be that omitted sample. Any test containing d and e must contain every sample of s. Otherwise its height is at least that of t, forcing e to pass t. If no such t exists, use e = d. Thus the trace on D equals the intersection of **all** traces containing d and e.

The last lemma yields a direct bound of one plus the cardinality of D × D on the number of traces, allowing one extra value for the empty trace. It avoids having to count all the possible ordinal heights. Repeated samples are allowed.

## Check and scope

Ran `lean Paths40.lean` with Lean 4.16.0 and Std. The output of `#print axioms` lists no dependencies for the first three theorems, propext and Quot.sound for both inverses, propext for indistinguishability, and propext, Classical.choice and Quot.sound for tracePair.

The code checks the stated combinatorial lemmas. The specialization to the first uncountable ordinal, topology, compactness, density, cardinal arithmetic, neighborhood and network conclusions, and the connection to the upstream Mathlib declaration remain written arguments. A first integration step is to realize the tests as clopen coordinates in the Boolean cube and prove that its closed path subspace carries the induced topology of the construction.
