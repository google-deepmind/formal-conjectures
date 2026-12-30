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
# The Davenport Constant Conjecture for Rank-Three Finite Abelian Groups

For a finite additive abelian group $G$, the *Davenport constant* $\mathsf{D}(G)$ is the smallest
positive integer $d$ such that every sequence of length at least $d$ over $G$ contains a nonempty
subsequence whose terms sum to $0$.

Writing $G \cong \mathbb{Z}/n_1\mathbb{Z} \oplus \dots \oplus \mathbb{Z}/n_r\mathbb{Z}$ with
$1 < n_1 \mid n_2 \mid \dots \mid n_r$, the elementary lower bound
$$
  \mathsf{D}(G) \ge 1 + \sum_{i=1}^r (n_i - 1)
$$
always holds. Olson (1969) proved equality for all finite abelian $p$-groups and for all groups of
rank $r \le 2$. Geroldinger and Schneider (1992) showed that equality can fail for rank $r \ge 4$.
Whether equality holds for every finite abelian group of rank $3$ remains a central open conjecture
in zero-sum theory.

*References:*
- [Wikipedia: Davenport constant](https://en.wikipedia.org/wiki/Davenport_constant)
- [arXiv:2611.20197](https://arxiv.org/abs/2611.20197) *Integral zero-sum incidence identities and
  Davenport constants in rank three* (2026).
- J. E. Olson, *A combinatorial problem on finite Abelian groups, I*, J. Number Theory 1(1)
  (1969), 8–10. [doi:10.1016/0022-314X(69)90021-3](https://doi.org/10.1016/0022-314X(69)90021-3)
- J. E. Olson, *A combinatorial problem on finite Abelian groups, II*, J. Number Theory 1(2)
  (1969), 195–199. [doi:10.1016/0022-314X(69)90037-7](https://doi.org/10.1016/0022-314X(69)90037-7)
- A. Geroldinger and R. Schneider, *On Davenport's constant*, J. Combin. Theory Ser. A 61(1)
  (1992), 147–152.
  [doi:10.1016/0097-3165(92)90061-X](https://doi.org/10.1016/0097-3165(92)90061-X)
-/

@[expose] public section

namespace DavenportConstantRankThree

/-- A sequence `s : List G` contains a nonempty zero-sum subsequence. -/
def HasNonemptyZeroSumSublist {G : Type*} [AddCommGroup G] (s : List G) : Prop :=
  ∃ t : List G, t.Sublist s ∧ t ≠ [] ∧ t.sum = 0

/-- The Davenport constant $\mathsf{D}(G)$ of an additive abelian group $G$: the least natural
number $d$ such that every list over $G$ of length at least $d$ has a nonempty zero-sum sublist. -/
noncomputable def davenportConstant (G : Type*) [AddCommGroup G] : ℕ :=
  sInf {d : ℕ | ∀ s : List G, d ≤ s.length → HasNonemptyZeroSumSublist s}

/--
**The Davenport Constant Conjecture for Rank-Three Finite Abelian Groups**.

For all positive integers $n_1, n_2, n_3 \ge 1$ with $n_1 \mid n_2$ and $n_2 \mid n_3$,
$$
  \mathsf{D}(\mathbb{Z}/n_1\mathbb{Z} \times \mathbb{Z}/n_2\mathbb{Z} \times \mathbb{Z}/n_3\mathbb{Z})
    = n_1 + n_2 + n_3 - 2.
$$
-/
@[category research open, AMS 11 20]
theorem davenport_constant_rank_three (n₁ n₂ n₃ : ℕ)
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hn₃ : 1 ≤ n₃) (h12 : n₁ ∣ n₂) (h23 : n₂ ∣ n₃) :
    davenportConstant (ZMod n₁ × ZMod n₂ × ZMod n₃) = n₁ + n₂ + n₃ - 2 := by
  sorry

/--
**Olson's theorem for rank-three $p$-groups** (Olson 1969).

For every prime $p$ and exponents $a \le b \le c$,
$$
  \mathsf{D}(\mathbb{Z}/p^a\mathbb{Z} \times \mathbb{Z}/p^b\mathbb{Z} \times \mathbb{Z}/p^c\mathbb{Z})
    = p^a + p^b + p^c - 2.
$$

An unconditional pure-Mathlib Lean 4 proof (verified against Lean 4.35.0, NanoDa, and `con-ron`
with `lake comparator`) is available in
`https://github.com/Magicalliuning/davenport-constant-olson-prime-power-lean` (commit `8b996c2`).
-/
@[category research solved, AMS 11 20]
theorem davenport_constant_rank_three.variants.prime_power (p a b c : ℕ)
    (hp : p.Prime) (hab : a ≤ b) (hbc : b ≤ c) :
    davenportConstant (ZMod (p ^ a) × ZMod (p ^ b) × ZMod (p ^ c)) =
      p ^ a + p ^ b + p ^ c - 2 := by
  sorry

/--
**Olson's theorem for rank-two finite abelian groups** (Olson 1969).

For all positive integers $n_1, n_2 \ge 1$ with $n_1 \mid n_2$,
$$
  \mathsf{D}(\mathbb{Z}/n_1\mathbb{Z} \times \mathbb{Z}/n_2\mathbb{Z}) = n_1 + n_2 - 1.
$$
-/
@[category research solved, AMS 11 20]
theorem davenport_constant_rank_three.variants.rank_two (n₁ n₂ : ℕ)
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (h12 : n₁ ∣ n₂) :
    davenportConstant (ZMod n₁ × ZMod n₂) = n₁ + n₂ - 1 := by
  sorry

/-- The Davenport constant of the trivial group $\mathbb{Z}/1\mathbb{Z}^3$ is $1$. -/
@[category test, AMS 11 20]
theorem davenportConstant_trivial :
    davenportConstant (ZMod 1 × ZMod 1 × ZMod 1) = 1 := by
  rw [davenportConstant]
  refine le_antisymm ?_ ?_
  · refine Nat.sInf_le ?_
    intro s hs
    cases s with
    | nil => simp at hs
    | cons x xs =>
      refine ⟨[x], ?_, by simp, ?_⟩
      · exact List.Sublist.cons_cons x (List.nil_sublist xs)
      · simp [Subsingleton.elim x 0]
  · refine le_csInf ?_ ?_
    · refine ⟨1, fun s hs => ?_⟩
      cases s with
      | nil => simp at hs
      | cons x xs =>
        exact ⟨[x], List.Sublist.cons_cons x (List.nil_sublist xs), by simp,
          by simp [Subsingleton.elim x 0]⟩
    · intro d hd
      by_contra hlt
      have hd0 : d = 0 := by omega
      subst hd0
      obtain ⟨t, hsub, hne, _⟩ := hd [] (le_refl 0)
      exact hne (List.sublist_nil.mp hsub)

/-- For $\mathbb{Z}/2\mathbb{Z}$, the Davenport constant is $2$. -/
@[category test, AMS 11 20]
theorem davenportConstant_zmod_two :
    davenportConstant (ZMod 2) = 2 := by
  have h2 : ∀ s : List (ZMod 2), 2 ≤ s.length → HasNonemptyZeroSumSublist s := by
    intro s hs
    match s with
    | [] | [_] => simp at hs
    | a :: b :: rest =>
      fin_cases a <;> fin_cases b
      · exact ⟨[0], List.Sublist.cons_cons 0 (List.nil_sublist _), by simp, by simp⟩
      · exact ⟨[0], List.Sublist.cons_cons 0 (List.nil_sublist _), by simp, by simp⟩
      · exact ⟨[0], List.Sublist.cons 1 (List.Sublist.cons_cons 0 (List.nil_sublist _)), by simp,
          by simp⟩
      · exact ⟨[1, 1], List.Sublist.cons_cons 1 (List.Sublist.cons_cons 1 (List.nil_sublist _)),
          by simp, by decide⟩
  rw [davenportConstant]
  refine le_antisymm (Nat.sInf_le h2) (le_csInf ⟨2, h2⟩ fun d hd => ?_)
  by_contra hlt
  have h1 : d ≤ 1 := by omega
  obtain ⟨t, hsub, hne, hsum⟩ := hd [1] (by simpa using h1)
  have ht : t = [1] := by
    rcases List.sublist_cons_iff.mp hsub with h | ⟨t', rfl, h'⟩
    · exact absurd (List.sublist_nil.mp h) hne
    · rw [List.sublist_nil.mp h']
  subst ht
  simp at hsum

end DavenportConstantRankThree
