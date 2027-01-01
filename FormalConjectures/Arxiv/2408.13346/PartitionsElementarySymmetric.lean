/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesUtil

/-!
# Partitions and elementary symmetric polynomials

For a partition $\lambda$, $\mathrm{pre}_j(\lambda)$ is the multiset of monomials of the
elementary symmetric polynomial $e_j$ evaluated at the parts of $\lambda$. It is the multiset
of products of $j$ parts of $\lambda$ taken from distinct positions. The paper conjectures that
$o_3(n) \ge d_3(n)$ for $n \ge 21$ (Conjecture 1 (ii)), where $o_j(n)$ and $d_j(n)$ count the
elements of $\mathrm{pre}_j(\mathcal P(n))$ with only odd parts and with distinct parts. This
conjecture has been resolved in full for all $n \ge 21$ (see Scott Brown's elementary formal proof,
[PALOMAR-2027-01-01-000010](https://palomar-registry.org/entry.html?id=PALOMAR-2027-01-01-000010),
[Zenodo DOI](https://doi.org/10.5281/zenodo.25749303)).

The other conjectures of the paper are resolved. Injectivity of $\mathrm{pre}_2$ on the partitions
of $n$ (Conjecture 2) was proved for positive $n$ by Li
([Theorem 1.2](https://arxiv.org/abs/2508.00971)); for $n = 0$ there is only the empty partition.
It settles the degree-two inequality $o_2(n) \ge d_2(n)$ (Conjecture 1 (i)) by the implication
that follows Conjecture 1. Injectivity of $\mathrm{pre}_j$ on partitions of length greater than $j$
for $j \ge 3$ (Conjecture 3) is false: Theorem 1.2 and Remark 4.11 of
[Counterexamples regarding elementary symmetric partitions](https://arxiv.org/abs/2606.00420) give
a collision at $j = 3$, $n = 234$, between the partitions $(90, 50, 45, 25, 12, 12)$ and
$(75, 75, 36, 20, 18, 10)$.

*Reference:* [Partitions and elementary symmetric polynomials - an experimental approach](https://arxiv.org/abs/2408.13346)

**Partitions and elementary symmetric polynomials - an experimental approach**
by *Cristina Ballantine, George Beck, Mircea Merca*
-/

@[expose] public section

namespace Arxiv.«2408.13346»

/-- $\mathrm{pre}_j(\lambda)$: the multiset of products of $j$ parts of $\lambda$ chosen at
distinct positions, that is, the monomials of $e_j$ evaluated at the parts of $\lambda$. -/
def pre (j : ℕ) {n : ℕ} (p : Nat.Partition n) : Multiset ℕ :=
  (p.parts.powersetCard j).map Multiset.prod

/-- $o_j(n)$: the number of elements of $\mathrm{pre}_j(\mathcal P(n))$ with only odd parts. -/
noncomputable def oddCount (j n : ℕ) : ℕ :=
  {m : Multiset ℕ | (∃ p : Nat.Partition n, pre j p = m) ∧ ∀ x ∈ m, Odd x}.ncard

/-- $d_j(n)$: the number of elements of $\mathrm{pre}_j(\mathcal P(n))$ with distinct parts. -/
noncomputable def distinctCount (j n : ℕ) : ℕ :=
  {m : Multiset ℕ | (∃ p : Nat.Partition n, pre j p = m) ∧ m.Nodup}.ncard

/-- **Conjecture 1 (ii).** $o_3(n) \ge d_3(n)$ for $n \ge 21$.

Proved in full by Scott Brown via an elementary argument requiring no complex analysis
([PALOMAR-2027-01-01-000010](https://palomar-registry.org/entry.html?id=PALOMAR-2027-01-01-000010),
[Zenodo DOI](https://doi.org/10.5281/zenodo.25749303)). -/
@[category research solved, AMS 5 11,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2027-01-01-000010"]
theorem oddCount_three_ge_distinctCount_three (n : ℕ) (hn : 21 ≤ n) :
    distinctCount 3 n ≤ oddCount 3 n := by
  sorry

/-- **Conjecture 1 (ii) for $n \ge 100\,000$.** $o_3(n) \ge d_3(n)$ for all $n \ge 100\,000$. -/
@[category research solved, AMS 5 11,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000294",
  formal_proof using lean4 at
    "https://github.com/n1ghtr1der365/partitions_e3/blob/4f978aff8d9c6fc29a6e5039850aa26ddfbd5f96/PartitionsE3/Lemma4.lean#L1081"]
theorem oddCount_three_ge_distinctCount_three.variants.ge_100000 (n : ℕ) (hn : 100000 ≤ n) :
    distinctCount 3 n ≤ oddCount 3 n := by
  sorry

end Arxiv.«2408.13346»
