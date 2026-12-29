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
# Erdős Problem 21

*References:*
- [erdosproblems.com/21](https://www.erdosproblems.com/21)
- [Er81] Erdős, P., *On the combinatorial problems which I would most like to see solved*.
  Combinatorica (1981), 25-42.
- [Er90] Erdős, Paul, *Some of my favourite unsolved problems*. A tribute to Paul Erdős (1990),
  467-478.
- [Er92b] Erdős, Paul, *Some of my favourite problems in various branches of combinatorics*.
  Matematiche (Catania) (1992), 231-240.
- [Er97f] Erdős, Paul, *Some unsolved problems*. Combinatorics, geometry and probability
  (Cambridge, 1993) (1997), 1-10.
- [ErLo75] Erdős, P. and Lovász, L., *Problems and results on $3$-chromatic hypergraphs and some
  related questions*. (1975), 609--627.
- [Ka92b] Kahn, Jeff, *On a problem of Erdős and Lovász: random lines in a projective plane*.
  Combinatorica (1992), 417-423.
- [Ka94] Kahn, Jeff, *On a problem of Erdős and Lovász. II. $n(r)=O(r)$*. J. Amer. Math. Soc.
  (1994), 125-143.
- [Tr14] A. Tripathi, *A result on intersecting families with maximum transversal size*.
  arXiv:1409.4610 (2014).
- [BaWa21] J. Barát and I. M. Wanless, *Intersecting and 2-intersecting hypergraphs with maximal
  covering number: the Erdős-Lovász theme revisited*. J. Combin. Des. (2021), 260-286.

*Claimed result:*
- [Si26] Sivashankar, V., *An Improved Lower Bound for the Erdős-Lovász Cover Number Problem*,
  arXiv preprint (2026, not yet refereed),
  [arXiv:2606.24878v2](https://arxiv.org/abs/2606.24878v2).
-/

@[expose] public section

open Filter

namespace Erdos21

/-- An Erdős–Lovász family of order `n`: an intersecting family of `n`-sets such that every set
of size at most `n - 1` is disjoint from some member. -/
def IsErdosLovaszFamily (n : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  (∀ A ∈ F, A.card = n) ∧ (∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) ∧
    ∀ S : Finset ℕ, S.card ≤ n - 1 → ∃ A ∈ F, Disjoint S A

/-- `f n` is the minimal size of an Erdős–Lovász family of order `n`. -/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ F : Finset (Finset ℕ), IsErdosLovaszFamily n F ∧ F.card = m}

/--
The singleton family $\{\{0\}\}$ is an Erdős–Lovász family of order $1$.

- **Intuition**: $\{0\}$ has size $1$, intersects itself, and the only set $S$ with
  $|S| \le 1 - 1 = 0$ is $\emptyset$, which is disjoint from $\{0\}$.
- **Necessity of conditions**: replacing $\{0\}$ by $\emptyset$ breaks $1$-uniformity and
  self-intersection ($\emptyset \cap \emptyset = \emptyset$); taking the empty family $\emptyset$
  fails the no-cover condition at $S = \emptyset$.
-/
@[category API, AMS 5]
lemma isErdosLovaszFamily_one_singleton :
    IsErdosLovaszFamily 1 {{0}} := by
  unfold IsErdosLovaszFamily
  refine ⟨by decide, by decide, ?_⟩
  intro S hS
  have hS0 : S = ∅ := Finset.card_eq_zero.mp (by simpa using hS)
  subst S
  exact ⟨{0}, by simp, by simp⟩

/--
Every Erdős–Lovász family of order $n$ is nonempty, hence has cardinality at least $1$.

- **Intuition**: since $|\emptyset| = 0 \le n - 1$ in $\mathbb{N}$, the covering condition applied
  to $S = \emptyset$ guarantees the existence of at least one member $A \in F$.
- **Necessity of hypotheses**: removing the covering condition allows the empty family
  $F = \emptyset$, which vacuously satisfies $n$-uniformity and pairwise intersection yet has
  $|F| = 0$. (Note: for $n = 0$, the statement holds vacuously since no family satisfies
  `IsErdosLovaszFamily 0 F`.)
-/
@[category API, AMS 5]
lemma one_le_card_of_isErdosLovaszFamily {n : ℕ} {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily n F) : 1 ≤ F.card := by
  obtain ⟨A, hA, _⟩ := hF.2.2 (∅ : Finset ℕ) (by simp)
  exact Finset.one_le_card.mpr ⟨A, hA⟩

/--
The triangle $K_3$, represented as $\{\{0, 1\}, \{1, 2\}, \{0, 2\}\}$, is an Erdős–Lovász family
of order $2$.

- **Intuition**: any two edges of $K_3$ share a vertex, while any set $S$ of size at most
  $2 - 1 = 1$ contains at most one vertex and is therefore disjoint from the opposite edge.
- **Necessity of conditions**: dropping any edge (e.g. $\{\{0, 1\}, \{0, 2\}\}$) allows the
  single vertex $S = \{0\}$ to hit every member, violating the covering condition.
-/
@[category API, AMS 5]
lemma isErdosLovaszFamily_two_triangle :
    IsErdosLovaszFamily 2 {{0, 1}, {1, 2}, {0, 2}} := by
  unfold IsErdosLovaszFamily
  refine ⟨by decide, by decide, ?_⟩
  intro S hS
  have hle : ∀ a ∈ S, ∀ b ∈ S, a = b := Finset.card_le_one.mp hS
  by_cases h0 : 0 ∈ S
  · refine ⟨{1, 2}, by simp, Finset.disjoint_left.mpr ?_⟩
    intro x hx hx'
    have hx0 : x = 0 := hle x hx 0 h0
    simp [hx0] at hx'
  · by_cases h1 : 1 ∈ S
    · refine ⟨{0, 2}, by simp, Finset.disjoint_left.mpr ?_⟩
      intro x hx hx'
      have hx1 : x = 1 := hle x hx 1 h1
      simp [hx1] at hx'
    · refine ⟨{0, 1}, by simp, Finset.disjoint_left.mpr ?_⟩
      intro x hx hx'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
      rcases hx' with rfl | rfl
      · exact h0 hx
      · exact h1 hx

/--
Every Erdős–Lovász family of order $2$ has cardinality at least $3$.

- **Intuition**: take any $A = \{a, b\} \in F$ ($a \neq b$, via $S = \emptyset$). The covering
  condition at $S = \{a\}$ yields $B \in F$ with $a \notin B$ (so $B \neq A$), and pairwise
  intersection $A \cap B \neq \emptyset$ forces $b \in B$. Applying the covering condition again
  at $S = \{b\}$ yields $C \in F$ with $b \notin C$, so $C \neq A$ and $C \neq B$, giving three
  distinct members $\{A, B, C\} \subseteq F$.
- **Necessity of hypotheses**:
  - Without pairwise intersection, $F = \{\{0, 1\}, \{2, 3\}\}$ is $2$-uniform with no $1$-vertex
    cover yet $|F| = 2$.
  - Without the covering condition, $F = \{\{0, 1\}, \{0, 2\}\}$ is a $2$-uniform intersecting
    family yet $|F| = 2$.
  - Without $2$-uniformity, $A$ cannot be split into two distinct elements $a \neq b$.
-/
@[category API, AMS 5]
lemma three_le_card_of_isErdosLovaszFamily_two {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 2 F) : 3 ≤ F.card := by
  obtain ⟨A, hA, _⟩ := hF.2.2 (∅ : Finset ℕ) (by simp)
  obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp (hF.1 A hA)
  obtain ⟨B, hB, hBa⟩ := hF.2.2 {a} (by simp)
  have haB : a ∉ B := Finset.disjoint_singleton_left.mp hBa
  have hAB : ({a, b} : Finset ℕ) ≠ B := by
    intro h
    rw [← h] at haB
    exact haB (by simp)
  obtain ⟨x, hx⟩ := hF.2.1 {a, b} hA B hB
  have ⟨hxA, hxB⟩ := Finset.mem_inter.mp hx
  have hbB : b ∈ B := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxA
    rcases hxA with rfl | rfl
    · exact False.elim (haB hxB)
    · exact hxB
  obtain ⟨C, hC, hCb⟩ := hF.2.2 {b} (by simp)
  have hbC : b ∉ C := Finset.disjoint_singleton_left.mp hCb
  have hAC : ({a, b} : Finset ℕ) ≠ C := by
    intro h
    rw [← h] at hbC
    exact hbC (by simp)
  have hBC : B ≠ C := by
    intro h
    rw [← h] at hbC
    exact hbC hbB
  let T : Finset (Finset ℕ) := {{a, b}, B, C}
  have hsub : T ⊆ F := by
    simp [T, Finset.insert_subset_iff, hA, hB, hC]
  have hnotMem : ({a, b} : Finset ℕ) ∉ ({B, C} : Finset (Finset ℕ)) := by
    simp [hAB, hAC]
  have hcard : T.card = 3 := by
    dsimp [T]
    rw [Finset.card_insert_of_notMem hnotMem, Finset.card_pair hBC]
  exact hcard ▸ Finset.card_le_card hsub

/--
It is trivial that $f(1) = 1$, witnessed by $\{\{0\}\}$ and nonemptiness of every order-$1$
Erdős–Lovász family.
-/
@[category test, AMS 5]
theorem f_one : f 1 = 1 := by
  have h1 : (1 : ℕ) ∈ {m : ℕ | ∃ F : Finset (Finset ℕ),
      IsErdosLovaszFamily 1 F ∧ F.card = m} :=
    ⟨{{0}}, isErdosLovaszFamily_one_singleton, by decide⟩
  unfold f
  apply le_antisymm
  · exact csInf_le' h1
  · refine le_csInf ⟨1, h1⟩ ?_
    rintro m ⟨F, hF, rfl⟩
    exact one_le_card_of_isErdosLovaszFamily hF

/--
It is trivial that $f(2) = 3$, witnessed by the triangle $K_3$ and the $3$-member lower bound for
every order-$2$ Erdős–Lovász family.
-/
@[category test, AMS 5]
theorem f_two : f 2 = 3 := by
  have h3 : (3 : ℕ) ∈
      {m : ℕ | ∃ F : Finset (Finset ℕ), IsErdosLovaszFamily 2 F ∧ F.card = m} :=
    ⟨{{0, 1}, {1, 2}, {0, 2}}, isErdosLovaszFamily_two_triangle, by decide⟩
  unfold f
  apply le_antisymm
  · exact csInf_le' h3
  · refine le_csInf ⟨3, h3⟩ ?_
    rintro m ⟨F, hF, rfl⟩
    exact three_le_card_of_isErdosLovaszFamily_two hF

set_option linter.style.formal_proof_palomar false in
/--
Let $f(n)$ be minimal such that there is an intersecting family $\mathcal{F}$ of sets of size $n$
(so $A\cap B\neq\emptyset$ for all $A,B\in \mathcal{F}$) with $\lvert \mathcal{F}\rvert=f(n)$
such that any set $S$ with $\lvert S\rvert \leq n-1$ is disjoint from at least one
$A\in \mathcal{F}$.

Is it true that
$$f(n) \ll n?$$

Conjectured by Erdős and Lovász [ErLo75], who proved that
$$\frac{8}{3}n-3\leq f(n) \ll n^{3/2}\log n$$
for all $n$. The upper bound was improved by Kahn [Ka92b] to $f(n) \ll n\log n$. (The upper
bound constructions in both cases are formed by taking a random set of lines from a projective
plane of order $n-1$, assuming $n-1$ is a prime power.)

This problem was solved by Kahn [Ka94] who proved the upper bound $f(n) \ll n$. The Erdős-Lovász
lower bound of $\frac{8}{3}n-O(1)$ has not been improved in the refereed literature, and it has
been speculated (see e.g. [Ka94]) that the correct answer is $3n+O(1)$.

The preprint [Si26] (not yet refereed) claims the lower bounds $f(n)\geq 3n-4$ for all $n\geq 1$
and $f(n)\geq \left(\frac{41-\sqrt{19}}{12}-o(1)\right)n$. Since
$\frac{41-\sqrt{19}}{12}\approx 3.053$, the second bound would refute this speculation.

It is trivial that $f(1)=1$ and $f(2)=3$. The values $f(3)=6$ and $f(4)=9$ were established by
Tripathi [Tr14]. Barát and Wanless [BaWa21] proved that $f(5)=13$, and that $13\leq f(6)\leq 18$.
-/
@[category research solved, question, AMS 5, formal_proof using lean4 at
  "https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos21.lean#L13036"]
theorem erdos_21 : ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, f n ≤ C * n := by
  sorry

/-- Erdős and Lovász [ErLo75] proved that $\frac{8}{3}n-3\leq f(n)$ for all $n$. -/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-08-000050&version=1"]
theorem erdos_21.variants.lower (n : ℕ) : (8 / 3 : ℝ) * n - 3 ≤ f n := by
  sorry

/-- It has been speculated (see e.g. [Ka94]) that the correct answer is $3n+O(1)$.

The preprint [Si26] (not yet refereed) claims that the answer is no: its Theorem 1(ii) states
$f(n)\geq \left(\frac{41-\sqrt{19}}{12}-o(1)\right)n$, and
$\frac{41-\sqrt{19}}{12}\approx 3.053$. -/
@[category research open, question, AMS 5]
theorem erdos_21.variants.three_n : ∃ C : ℕ, ∀ᶠ n : ℕ in atTop,
    f n ≤ 3 * n + C ∧ 3 * n ≤ f n + C := by
  sorry

/-- $f(1)=1$, $f(2)=3$, $f(3)=6$ [Tr14], $f(4)=9$ [Tr14] and $f(5)=13$ [BaWa21]. -/
@[category research solved, AMS 5]
theorem erdos_21.variants.small_values : f 1 = 1 ∧ f 2 = 3 ∧ f 3 = 6 ∧ f 4 = 9 ∧ f 5 = 13 := by
  sorry

/-- Tripathi [Tr14] established that $f(3) = 6$. -/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-08-000066&version=1"]
theorem erdos_21.variants.f_three : f 3 = 6 := by
  sorry

/-- Tripathi [Tr14] established that $f(4) = 9$. -/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-12-000062&version=1"]
theorem erdos_21.variants.f_four : f 4 = 9 := by
  sorry

end Erdos21
