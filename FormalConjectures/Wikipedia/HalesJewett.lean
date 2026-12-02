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
- [MH26] Y. Mouhib and L. Halbeisen, *Lower Bounds for the Hales-Jewett Numbers via Symmetric and
  One-Weight Colorings*, arXiv:2606.22155 (2026).
- [Mo26] Y. Mouhib, *More Lower Bounds for Hales-Jewett and van der Waerden Numbers*,
  arXiv:2611.22205 (2026).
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

/--
Hindman and Tressler [HT14] proved that $HJ(3, 2) = 4$.
-/
@[category research solved, AMS 5]
theorem hales_jewett_three_two : halesJewettNumber 3 2 = 4 := by
  sorry

def hales_jewett_four_two.answer : ℕ := sorry

/--
Determine the Hales–Jewett number $HJ(4, 2)$: the least dimension $n$ such that every
$2$-colouring of $[4]^n$ contains a monochromatic combinatorial line.
-/
@[category research open, question value, AMS 5]
theorem hales_jewett_four_two : halesJewettNumber 4 2 = hales_jewett_four_two.answer := by
  sorry

def hales_jewett_three_three.answer : ℕ := sorry

/--
Determine the Hales–Jewett number $HJ(3, 3)$: the least dimension $n$ such that every
$3$-colouring of $[3]^n$ contains a monochromatic combinatorial line.
-/
@[category research open, question value, AMS 5]
theorem hales_jewett_three_three : halesJewettNumber 3 3 = hales_jewett_three_three.answer := by
  sorry

end HalesJewett
