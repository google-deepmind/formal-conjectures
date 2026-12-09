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
of products of $j$ parts of $\lambda$ taken from distinct positions. The paper conjectures
that $\mathrm{pre}_2$ is injective on the partitions of $n$, that $\mathrm{pre}_j$ is injective
on partitions of length greater than $j$ for $j \ge 3$, and that $\mathrm{pre}_j(\mathcal P(n))$
contains at least as many odd-part elements as distinct-part elements for $j = 2$ and for
$j = 3$ with $n \ge 21$.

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

/-- **Conjecture 1 (i).** $o_2(n) \ge d_2(n)$ for all $n \ge 0$. -/
@[category research open, AMS 5 11]
theorem oddCount_two_ge_distinctCount_two (n : ℕ) : distinctCount 2 n ≤ oddCount 2 n := by
  sorry

/-- **Conjecture 1 (ii).** $o_3(n) \ge d_3(n)$ for $n \ge 21$. -/
@[category research open, AMS 5 11]
theorem oddCount_three_ge_distinctCount_three (n : ℕ) (hn : 21 ≤ n) :
    distinctCount 3 n ≤ oddCount 3 n := by
  sorry

/-- **Conjecture 2.** $\mathrm{pre}_2$ is injective on the partitions of $n$. -/
@[category research open, AMS 5 11]
theorem pre_two_injective (n : ℕ) : Function.Injective (pre 2 (n := n)) := by
  sorry

/-- **Conjecture 3.** For $j \ge 3$, $\mathrm{pre}_j$ is injective on the partitions of $n$ of
length greater than $j$. -/
@[category research open, AMS 5 11]
theorem pre_injOn_long (j n : ℕ) (hj : 3 ≤ j) :
    Set.InjOn (pre j (n := n)) {p : Nat.Partition n | j < p.parts.card} := by
  sorry

end Arxiv.«2408.13346»
