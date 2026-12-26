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
# Problem 21.74

by S. Kohl

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.74.
-/

@[expose] public section

namespace Kourovka.«21.74»

/-- A code for a class transposition: $(r_1, m_1, r_2, m_2)$ stands for
$\tau_{r_1(m_1), r_2(m_2)}$. -/
abbrev CTCode : Type := ℕ × ℕ × ℕ × ℕ

/-- The residue class $r(m) = \{r + km \mid k \in \mathbb{Z}\}$. -/
def residueClass (r m : ℕ) : Set ℤ :=
  {z | ∃ k : ℤ, z = r + k * m}

/--
A code $(r_1, m_1, r_2, m_2)$ is valid if $0 \leqslant r_i < m_i$ and the residue classes
$r_1(m_1)$ and $r_2(m_2)$ are disjoint.
-/
def IsValidCode (c : CTCode) : Prop :=
  c.1 < c.2.1 ∧ c.2.2.1 < c.2.2.2 ∧
    Disjoint (residueClass c.1 c.2.1) (residueClass c.2.2.1 c.2.2.2)

/--
The map underlying the class transposition $\tau_{r_1(m_1), r_2(m_2)}$: it sends
$r_1 + km_1$ to $r_2 + km_2$ and $r_2 + km_2$ to $r_1 + km_1$, and fixes everything else.
-/
noncomputable def ctFun (c : CTCode) (z : ℤ) : ℤ :=
  open scoped Classical in
  if z ∈ residueClass c.1 c.2.1 then
    (c.2.2.1 : ℤ) + (z - c.1) / c.2.1 * c.2.2.2
  else if z ∈ residueClass c.2.2.1 c.2.2.2 then
    (c.1 : ℤ) + (z - c.2.2.1) / c.2.2.2 * c.2.1
  else z

/-- On the residue class $r_1(m_1)$, the map sends $r_1 + km_1$ to $r_2 + km_2$. -/
@[category API, AMS 20]
theorem ctFun_left (c : CTCode) (_hc : IsValidCode c) {z : ℤ}
    (hz : z ∈ residueClass c.1 c.2.1) :
    ctFun c z = (c.2.2.1 : ℤ) + (z - c.1) / c.2.1 * c.2.2.2 ∧
      ctFun c z ∈ residueClass c.2.2.1 c.2.2.2 := by
  have h1 : ctFun c z = (c.2.2.1 : ℤ) + (z - c.1) / c.2.1 * c.2.2.2 := by
    simp [ctFun, hz]
  exact ⟨h1, ⟨(z - c.1) / c.2.1, h1⟩⟩

/-- On the residue class $r_2(m_2)$, the map sends $r_2 + km_2$ to $r_1 + km_1$. -/
@[category API, AMS 20]
theorem ctFun_right (c : CTCode) (hc : IsValidCode c) {z : ℤ}
    (hz : z ∈ residueClass c.2.2.1 c.2.2.2) :
    ctFun c z = (c.1 : ℤ) + (z - c.2.2.1) / c.2.2.2 * c.2.1 ∧
      ctFun c z ∈ residueClass c.1 c.2.1 := by
  have hnot : z ∉ residueClass c.1 c.2.1 := fun h => Set.disjoint_left.mp hc.2.2 h hz
  have h1 : ctFun c z = (c.1 : ℤ) + (z - c.2.2.1) / c.2.2.2 * c.2.1 := by
    simp [ctFun, hnot, hz]
  exact ⟨h1, ⟨(z - c.2.2.1) / c.2.2.2, h1⟩⟩

/-- Outside both residue classes the map fixes the point. -/
@[category API, AMS 20]
theorem ctFun_outside (c : CTCode) {z : ℤ} (h1 : z ∉ residueClass c.1 c.2.1)
    (h2 : z ∉ residueClass c.2.2.1 c.2.2.2) : ctFun c z = z := by
  simp [ctFun, h1, h2]

/-- For a valid code, the underlying map is an involution. -/
@[category API, AMS 20]
theorem ctFun_involutive (c : CTCode) (hc : IsValidCode c) : Function.Involutive (ctFun c) := by
  intro z
  have hm1 : (c.2.1 : ℤ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by
    rintro h; have := hc.1; omega)).ne'
  have hm2 : (c.2.2.2 : ℤ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by
    rintro h; have := hc.2.1; omega)).ne'
  by_cases h1 : z ∈ residueClass c.1 c.2.1
  · obtain ⟨k, hk⟩ := h1
    have e1 : (z - c.1) / c.2.1 = k := by
      rw [hk]; rw [show (c.1 : ℤ) + k * c.2.1 - c.1 = k * c.2.1 by ring]
      exact Int.mul_ediv_cancel k hm1
    obtain ⟨hv, hmem⟩ := ctFun_left c hc ⟨k, hk⟩
    obtain ⟨hv2, -⟩ := ctFun_right c hc hmem
    rw [hv2, hv, e1]
    rw [show (c.2.2.1 : ℤ) + k * c.2.2.2 - c.2.2.1 = k * c.2.2.2 by ring,
      Int.mul_ediv_cancel k hm2]
    rw [← hk]
  · by_cases h2 : z ∈ residueClass c.2.2.1 c.2.2.2
    · obtain ⟨k, hk⟩ := h2
      have e1 : (z - c.2.2.1) / c.2.2.2 = k := by
        rw [hk]; rw [show (c.2.2.1 : ℤ) + k * c.2.2.2 - c.2.2.1 = k * c.2.2.2 by ring]
        exact Int.mul_ediv_cancel k hm2
      obtain ⟨hv, hmem⟩ := ctFun_right c hc ⟨k, hk⟩
      obtain ⟨hv2, -⟩ := ctFun_left c hc hmem
      rw [hv2, hv, e1]
      rw [show (c.1 : ℤ) + k * c.2.1 - c.1 = k * c.2.1 by ring,
        Int.mul_ediv_cancel k hm1]
      rw [← hk]
    · rw [ctFun_outside c h1 h2, ctFun_outside c h1 h2]

/--
The class transposition $\tau_{r_1(m_1), r_2(m_2)}$: the involution of $\mathbb{Z}$ which
interchanges $r_1 + km_1$ and $r_2 + km_2$ for each integer $k$ and fixes everything else.
An invalid code is sent to the identity.
-/
noncomputable def classTransposition (c : CTCode) : Equiv.Perm ℤ :=
  open scoped Classical in
  if hc : IsValidCode c then (ctFun_involutive c hc).toPerm else 1

/-- The permutation of $\mathbb{Z}$ represented by a list of class transposition codes. -/
noncomputable def evalCodes (l : List CTCode) : Equiv.Perm ℤ :=
  (l.map classTransposition).prod

/-- A list of codes is valid if every code in it is valid. -/
def IsValidList (l : List CTCode) : Prop :=
  ∀ c ∈ l, IsValidCode c

/--
The group $\mathrm{CT}(\mathbb{Z})$ generated by all class transpositions, as a subgroup of the
permutations of $\mathbb{Z}$.
-/
def CT : Subgroup (Equiv.Perm ℤ) :=
  Subgroup.closure {τ | ∃ c, IsValidCode c ∧ τ = classTransposition c}

/--
A partition of $\mathbb{Z}$ into residue classes is given by a finite set of pairs $(r, m)$
whose residue classes $r(m)$ are pairwise disjoint and cover $\mathbb{Z}$. It is nontrivial if
it has more than one part, that is, if it is not the partition $\{0(1)\} = \{\mathbb{Z}\}$.
-/
def IsResidueClassPartition (P : Finset (ℕ × ℕ)) : Prop :=
  (∀ q ∈ P, q.1 < q.2) ∧
    (∀ q ∈ P, ∀ q' ∈ P, q ≠ q' →
      Disjoint (residueClass q.1 q.2) (residueClass q'.1 q'.2)) ∧
      ∀ z : ℤ, ∃ q ∈ P, z ∈ residueClass q.1 q.2

/-- A permutation $g$ of $\mathbb{Z}$ permutes a partition if it maps every part onto a part. -/
def PermutesPartition (g : Equiv.Perm ℤ) (P : Finset (ℕ × ℕ)) : Prop :=
  ∀ q ∈ P, ∃ q' ∈ P, g '' residueClass q.1 q.2 = residueClass q'.1 q'.2

/--
Is it algorithmically decidable whether a given element $g \in \mathrm{CT}(\mathbb{Z})$
(a) permutes a nontrivial partition of $\mathbb{Z}$ into residue classes?

See the definition of $\mathrm{CT}(\mathbb{Z})$ in 17.57. Elements are given as finite products
of class transpositions, coded by lists of quadruples $(r_1, m_1, r_2, m_2)$.
-/
@[category research open, question, AMS 3 20]
theorem kourovka_21_74a :
    ComputablePred fun l : List CTCode =>
      IsValidList l ∧ ∃ P : Finset (ℕ × ℕ), IsResidueClassPartition P ∧ 1 < P.card ∧
        PermutesPartition (evalCodes l) P := by
  sorry

/--
(b) Is it algorithmically decidable whether a given element $g \in \mathrm{CT}(\mathbb{Z})$
has only finite cycles?

An element has only finite cycles if every orbit of $g$ on $\mathbb{Z}$ is finite, that is, if
every integer is periodic under $g$.
-/
@[category research open, question, AMS 3 20]
theorem kourovka_21_74b :
    ComputablePred fun l : List CTCode =>
      IsValidList l ∧ ∀ z : ℤ, ∃ n : ℕ, 0 < n ∧ (evalCodes l ^ n) z = z := by
  sorry

/--
(c) Is it algorithmically decidable whether a given element $g \in \mathrm{CT}(\mathbb{Z})$
has no finite cycles?

An element has no finite cycles if no orbit of $g$ on $\mathbb{Z}$ is finite, that is, if no
integer is periodic under $g$.
-/
@[category research open, question, AMS 3 20]
theorem kourovka_21_74c :
    ComputablePred fun l : List CTCode =>
      IsValidList l ∧ ∀ z : ℤ, ∀ n : ℕ, 0 < n → (evalCodes l ^ n) z ≠ z := by
  sorry

/-- The partition $\{0(1)\}$ of $\mathbb{Z}$ into the single residue class $\mathbb{Z}$ is a
partition into residue classes. -/
@[category test, AMS 20]
theorem isResidueClassPartition_singleton : IsResidueClassPartition {(0, 1)} := by
  refine ⟨by simp, by simp, fun z => ⟨(0, 1), by simp, ⟨z, by simp⟩⟩⟩

end Kourovka.«21.74»
