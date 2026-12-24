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
# Hales–Jewett numbers

The Hales–Jewett number $HJ(t, r)$ is the least dimension $n$ such that every $r$-colouring of
$[t]^n$ contains a monochromatic combinatorial line.

The Hales–Jewett theorem guarantees that $HJ(t, r)$ is finite for all $t, r \ge 1$. For $t = 2$,
one has $HJ(2, r) = r$, and for $t = 3, r = 2$, Hindman and Tressler established $HJ(3, 2) = 4$.
Almost all larger values remain open, including $HJ(4, 2)$ and $HJ(3, 3)$.

*References:*
- [Wikipedia: Hales–Jewett theorem](https://en.wikipedia.org/wiki/Hales%E2%80%93Jewett_theorem)
- [HT14] N. Hindman and E. Tressler, *The first nontrivial Hales-Jewett number is four*,
  Ars Combinatoria **113** (2014), 385–390.
- [La16] M. Lavrov, *An upper bound for the Hales-Jewett number $HJ(4, 2)$*,
  SIAM J. Discrete Math. **30** (2016), no. 2, 1333–1342.
- [Co22] D. Conlon, *Monochromatic combinatorial lines of length three*,
  Proc. Amer. Math. Soc. **150** (2022), 1–4.
- [MH26] Y. Mouhib and L. Halbeisen, *Lower Bounds for the Hales-Jewett Numbers via Symmetric and
  One-Weight Colorings*, [arXiv:2606.22155](https://arxiv.org/abs/2606.22155) (2026).
-/

@[expose] public section

namespace HalesJewett

/-- `IsHalesJewett n t r` holds when every $r$-colouring of the $n$-dimensional discrete cube
$[t]^n$ contains a monochromatic combinatorial line. -/
def IsHalesJewett (n t r : ℕ) : Prop :=
  ∀ C : (Fin n → Fin t) → Fin r, ∃ l : Combinatorics.Line (Fin t) (Fin n), l.IsMono C

/-- The Hales–Jewett number $HJ(t, r)$: the least $n$ such that every $r$-colouring of $[t]^n$
contains a monochromatic combinatorial line. -/
noncomputable def halesJewettNumber (t r : ℕ) : ℕ :=
  sInf {n : ℕ | IsHalesJewett n t r}

/-- By the Hales–Jewett theorem, `{n | IsHalesJewett n t r}` is always nonempty. -/
@[category API, AMS 5]
theorem IsHalesJewett.nonempty (t r : ℕ) : {n : ℕ | IsHalesJewett n t r}.Nonempty := by
  obtain ⟨ι, _, hι⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin t) (Fin r)
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, fun C ↦ ?_⟩
  obtain ⟨l, c, hc⟩ := hι fun v ↦ C (v ∘ e)
  refine ⟨⟨l.idxFun ∘ e, l.proper.elim fun i hi ↦ ⟨e.symm i, by simp [hi]⟩⟩, c, fun x ↦ ?_⟩
  exact hc x

/-- Monotonicity of `IsHalesJewett` in the dimension `n` when the alphabet `[t]` is nonempty. -/
@[category API, AMS 5]
theorem IsHalesJewett.succ {n t r : ℕ} (ht : 0 < t) (h : IsHalesJewett n t r) :
    IsHalesJewett (n + 1) t r := by
  intro C
  obtain ⟨l, c, hc⟩ := h fun w ↦ C (Fin.snoc w ⟨0, ht⟩)
  let l' : Combinatorics.Line (Fin t) (Fin (n + 1)) :=
    ⟨Fin.snoc l.idxFun (some ⟨0, ht⟩),
      let ⟨i, hi⟩ := l.proper
      ⟨Fin.castSucc i, by simp [hi]⟩⟩
  refine ⟨l', c, fun x ↦ ?_⟩
  have h_eq : l' x = Fin.snoc (l x) ⟨0, ht⟩ := by
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [l', Combinatorics.Line.coe_apply]
  simpa [h_eq] using hc x

/-- Sanity check: `IsHalesJewett 1 t 1` holds for any positive alphabet size `t`. -/
@[category test, AMS 5]
theorem isHalesJewett_one_one {t : ℕ} (_ht : 0 < t) : IsHalesJewett 1 t 1 := by
  intro C
  refine ⟨⟨fun _ ↦ none, ⟨0, rfl⟩⟩, 0, fun x ↦ Subsingleton.elim _ _⟩

/-- Sanity check: $HJ(2, 2) = 2$. -/
@[category test, AMS 5]
theorem halesJewettNumber_two_two : halesJewettNumber 2 2 = 2 := by
  have h2 : IsHalesJewett 2 2 2 := by
    intro C
    by_cases h00 : C ![0, 0] = C ![1, 1]
    · refine ⟨⟨![none, none], ⟨0, rfl⟩⟩, C ![0, 0], fun x ↦ ?_⟩
      fin_cases x
      · exact congrArg C (by ext i; fin_cases i <;> rfl)
      · exact (congrArg C (by ext i; fin_cases i <;> rfl)).trans h00.symm
    · by_cases h01 : C ![0, 1] = C ![0, 0]
      · refine ⟨⟨![some 0, none], ⟨1, rfl⟩⟩, C ![0, 0], fun x ↦ ?_⟩
        fin_cases x
        · exact congrArg C (by ext i; fin_cases i <;> rfl)
        · exact (congrArg C (by ext i; fin_cases i <;> rfl)).trans h01
      · have hf2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a ↦ by
          fin_cases a
          · exact Or.inl rfl
          · exact Or.inr rfl
        have h11 : C ![0, 1] = C ![1, 1] := by
          rcases hf2 (C ![0, 0]) with h0 | h0 <;>
          rcases hf2 (C ![1, 1]) with h1 | h1 <;>
          rcases hf2 (C ![0, 1]) with h2' | h2' <;>
          simp_all
        refine ⟨⟨![none, some 1], ⟨0, rfl⟩⟩, C ![0, 1], fun x ↦ ?_⟩
        fin_cases x
        · exact congrArg C (by ext i; fin_cases i <;> rfl)
        · exact (congrArg C (by ext i; fin_cases i <;> rfl)).trans h11.symm
  refine le_antisymm (Nat.sInf_le h2) (le_csInf (IsHalesJewett.nonempty 2 2) fun n hn ↦ ?_)
  by_contra hlt
  have h01 : n = 0 ∨ n = 1 := by omega
  rcases h01 with rfl | rfl
  · obtain ⟨l, _⟩ := hn (fun _ ↦ 0)
    obtain ⟨i, _⟩ := l.proper
    exact Fin.elim0 i
  · obtain ⟨l, c, hc⟩ := hn fun w ↦ w 0
    have hl0 : l.idxFun 0 = none :=
      let ⟨i, hi⟩ := l.proper; Subsingleton.elim i 0 ▸ hi
    have h0 : (l.idxFun 0).getD 0 = c := hc 0
    have h1 : (l.idxFun 0).getD 1 = c := hc 1
    rw [hl0] at h0 h1
    exact absurd (h0.trans h1.symm) (by decide)

/--
Hindman and Tressler [HT14] proved that $HJ(3, 2) = 4$.
-/
@[category research solved, AMS 5]
theorem hales_jewett_three_two : halesJewettNumber 3 2 = 4 := by
  sorry

def hales_jewett_four_two.answer : ℕ := by sorry

/--
Determine the Hales–Jewett number $HJ(4, 2)$: the least dimension $n$ such that every
$2$-colouring of $[4]^n$ contains a monochromatic combinatorial line.

Lavrov [La16] proved $HJ(4, 2) \le 10^{11}$ and Mouhib–Halbeisen [MH26] proved $HJ(4, 2) \ge 14$.
-/
@[category research open, question value, AMS 5]
theorem hales_jewett_four_two : halesJewettNumber 4 2 = hales_jewett_four_two.answer := by
  sorry

def hales_jewett_three_three.answer : ℕ := by sorry

/--
Determine the Hales–Jewett number $HJ(3, 3)$: the least dimension $n$ such that every
$3$-colouring of $[3]^n$ contains a monochromatic combinatorial line.

Conlon [Co22] proved $HJ(3, 3) \le 3^{36} + 732$ and Mouhib–Halbeisen [MH26] proved
$HJ(3, 3) \ge 22$.
-/
@[category research open, question value, AMS 5]
theorem hales_jewett_three_three : halesJewettNumber 3 3 = hales_jewett_three_three.answer := by
  sorry

end HalesJewett
