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
# Problem 21.73

by S. Kohl

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.73.
-/

@[expose] public section

namespace Kourovka.«21.73»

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
Is the conjugacy problem in $\mathrm{CT}(\mathbb{Z})$ algorithmically decidable?

Elements of $\mathrm{CT}(\mathbb{Z})$ are given as finite products of class transpositions,
coded by lists of quadruples $(r_1, m_1, r_2, m_2)$. The conjugacy problem is decidable if there
is an algorithm which, given two valid lists, decides whether the elements they represent are
conjugate in $\mathrm{CT}(\mathbb{Z})$.
-/
@[category research open, question, AMS 3 20]
theorem kourovka_21_73 :
    ComputablePred fun p : List CTCode × List CTCode =>
      IsValidList p.1 ∧ IsValidList p.2 ∧
        ∃ h ∈ CT, h * evalCodes p.1 * h⁻¹ = evalCodes p.2 := by
  sorry

end Kourovka.«21.73»
