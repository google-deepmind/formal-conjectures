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
# The pancake limit problem

A prefix reversal, or flip, reverses an initial segment of a stack. The pancake number $p(n)$ is
the largest number of flips needed to sort a stack of $n$ pancakes. Equivalently, $p(n)$ is the
diameter of the pancake graph on the permutations of $[n]$.

The growth of $p(n)$ is linear: published bounds give $15n/14 \le p(n) \le (5n+5)/3$ for large
$n$. It is not known whether $p(n)/n$ converges.

*References:*
* [GP79] Gates, W. H. and Papadimitriou, C. H. (1979). "Bounds for sorting by prefix reversal."
  *Discrete Math.* 27, pp. 47--57.
* [HS97] Heydari, M. H. and Sudborough, I. H. (1997). "On the diameter of the pancake network."
  *J. Algorithms* 25, pp. 67--94.
* [West](https://www.dwest.web.illinois.edu/openp/pancake.html), the pancake problems
-/

@[expose] public section

noncomputable section

open Equiv Filter
open scoped Topology

namespace PancakeLimit

/-- A stack of `n` pancakes is a permutation of `Fin n`. The value `π i` is the pancake in
position `i`, with position `0` at the top. -/
abbrev Stack (n : ℕ) := Perm (Fin n)

/-- The sorted stack. -/
def sorted (n : ℕ) : Stack n := 1

/-- The position map that reverses the first `k` places. -/
def revIndex (n k : ℕ) (hk : k ≤ n) (i : Fin n) : Fin n :=
  if (i : ℕ) < k then ⟨k - 1 - i, by omega⟩ else i

@[category API, AMS 5]
lemma revIndex_lt {n k : ℕ} (hk : k ≤ n) {i : Fin n} (hi : (i : ℕ) < k) :
    (revIndex n k hk i : ℕ) = k - 1 - i := by
  simp [revIndex, hi]

@[category API, AMS 5]
lemma revIndex_involutive {n k : ℕ} (hk : k ≤ n) (i : Fin n) :
    revIndex n k hk (revIndex n k hk i) = i := by
  by_cases hi : (i : ℕ) < k
  · have hrev : (revIndex n k hk i : ℕ) < k := by
      rw [revIndex_lt hk hi]
      omega
    apply Fin.ext
    rw [revIndex_lt hk hrev, revIndex_lt hk hi]
    omega
  · have hrev : ¬ (revIndex n k hk i : ℕ) < k := by
      simp [revIndex, hi]
    simp [revIndex, hi]

/-- Reverse the prefix of length `k`. If `k` is not a valid flip length, the stack is unchanged. -/
def flip (n k : ℕ) (π : Stack n) : Stack n :=
  if h : 2 ≤ k ∧ k ≤ n then
    (Equiv.mk (revIndex n k h.2) (revIndex n k h.2)
        (revIndex_involutive h.2) (revIndex_involutive h.2)).trans π
  else π

/-- Apply a sequence of flips, from left to right. -/
def applyFlips (n : ℕ) (π : Stack n) : List ℕ → Stack n
  | [] => π
  | k :: ks => applyFlips n (flip n k π) ks

/-- `π` can be sorted in `m` flips. -/
def SortableIn (n : ℕ) (π : Stack n) (m : ℕ) : Prop :=
  ∃ ks : List ℕ, ks.length = m ∧ (∀ k ∈ ks, 2 ≤ k ∧ k ≤ n) ∧ applyFlips n π ks = sorted n

/-- The least number of flips that sorts `π`. -/
def pancakeDist (n : ℕ) (π : Stack n) : ℕ :=
  sInf { m | SortableIn n π m }

/-- The pancake number $p(n)$: the worst-case number of flips needed to sort a stack of `n`
pancakes. -/
def pancakeNumber (n : ℕ) : ℕ :=
  Finset.univ.sup (pancakeDist n)

/-- A flip of valid length is an involution. -/
@[category API, AMS 5]
theorem flip_flip (n k : ℕ) (hk : 2 ≤ k ∧ k ≤ n) (π : Stack n) :
    flip n k (flip n k π) = π := by
  simp only [flip, hk, and_self, ↓reduceDIte]
  ext i
  simp [Equiv.trans_apply, revIndex_involutive]

/-- The identity stack is already sorted. -/
@[category API, AMS 5]
theorem sortableIn_sorted (n : ℕ) : SortableIn n (sorted n) 0 :=
  ⟨[], rfl, by simp, rfl⟩

/-- The pancake distance of the sorted stack is $0$. -/
@[category API, AMS 5]
theorem pancakeDist_sorted (n : ℕ) : pancakeDist n (sorted n) = 0 :=
  Nat.sInf_eq_zero.mpr (Or.inl (sortableIn_sorted n))

/-- There is only one stack of one pancake, and it is sorted. -/
@[category API, AMS 5]
theorem pancakeNumber_one : pancakeNumber 1 = 0 := by
  have h : ∀ π : Stack 1, π = sorted 1 := fun π => Subsingleton.elim _ _
  simp [pancakeNumber, h, pancakeDist_sorted]

@[category API, AMS 5]
lemma applyFlips_append (n : ℕ) (π : Stack n) (ks ls : List ℕ) :
    applyFlips n π (ks ++ ls) = applyFlips n (applyFlips n π ks) ls := by
  induction ks generalizing π with
  | nil => rfl
  | cons k ks ih => simp [applyFlips, ih]

/-- A flip whose length is at most `n` does not move the bottom pancake of a stack of `n + 1`. -/
@[category API, AMS 5]
lemma flip_last_of_le {n k : ℕ} (hk : k ≤ n) (π : Stack (n + 1)) :
    flip (n + 1) k π (Fin.last n) = π (Fin.last n) := by
  by_cases h : 2 ≤ k ∧ k ≤ n + 1
  · have hnot : ¬ (Fin.last n : ℕ) < k := by
      simp [Fin.val_last]
      omega
    have hidx : revIndex (n + 1) k h.2 (Fin.last n) = Fin.last n := by
      unfold revIndex
      rw [ite_eq_right hnot]
    simp [flip, h, Equiv.trans_apply, hidx]
  · simp [flip, h]

/-- If the largest pancake is already on the bottom, the first `n` positions form a stack of the
remaining pancakes. -/
def restrictBottom {n : ℕ} (π : Stack (n + 1)) (hbot : π (Fin.last n) = Fin.last n) : Stack n where
  toFun i :=
    (π i.castSucc).castPred (by
      intro h
      have : i.castSucc = Fin.last n := π.injective (h.trans hbot.symm)
      exact Fin.castSucc_ne_last i this)
  invFun i :=
    (π.symm i.castSucc).castPred (by
      intro h
      have hπ : π (Fin.last n) = i.castSucc := by
        rw [← h, π.apply_symm_apply]
      have : i.castSucc = Fin.last n := hπ.symm.trans hbot
      exact Fin.castSucc_ne_last i this)
  left_inv i := by
    apply Fin.castSucc_injective
    simp [Fin.castSucc_castPred, π.symm_apply_apply]
  right_inv i := by
    apply Fin.castSucc_injective
    simp [Fin.castSucc_castPred, π.apply_symm_apply]

/-- Lift a flip of the restricted stack to the original stack. The bottom pancake stays put. -/
@[category API, AMS 5]
lemma flip_restrictBottom {n k : ℕ} (hk : 2 ≤ k ∧ k ≤ n) {π : Stack (n + 1)}
    (hbot : π (Fin.last n) = Fin.last n) :
    restrictBottom (flip (n + 1) k π) (by
      rw [flip_last_of_le hk.2, hbot]) =
      flip n k (restrictBottom π hbot) := by
  ext i
  have hk' : 2 ≤ k ∧ k ≤ n + 1 := ⟨hk.1, Nat.le_succ_of_le hk.2⟩
  simp [flip, hk, hk', restrictBottom, Equiv.trans_apply]
  by_cases hi : (i : ℕ) < k
  · have hcast : ((i.castSucc : Fin (n + 1)) : ℕ) < k := by simpa using hi
    simp [revIndex, hi]
  · have hcast : ¬ ((i.castSucc : Fin (n + 1)) : ℕ) < k := by simpa using hi
    simp [revIndex, hi]

@[category API, AMS 5]
lemma applyFlips_restrictBottom {n : ℕ} {π : Stack (n + 1)}
    (hbot : π (Fin.last n) = Fin.last n) (ks : List ℕ)
    (hks : ∀ k ∈ ks, 2 ≤ k ∧ k ≤ n) :
    ∃ hbot' : applyFlips (n + 1) π ks (Fin.last n) = Fin.last n,
      restrictBottom (applyFlips (n + 1) π ks) hbot' =
        applyFlips n (restrictBottom π hbot) ks := by
  induction ks generalizing π with
  | nil => exact ⟨hbot, rfl⟩
  | cons k ks ih =>
    have hk := hks k (by simp)
    have hbot1 : flip (n + 1) k π (Fin.last n) = Fin.last n := by
      rw [flip_last_of_le hk.2, hbot]
    obtain ⟨hbot', hres⟩ := ih hbot1 (fun k' hk' => hks k' (by simp [hk']))
    refine ⟨hbot', ?_⟩
    simp only [applyFlips]
    rw [hres, flip_restrictBottom hk hbot]

/-- Every stack can be sorted by prefix reversals. -/
@[category API, AMS 5]
theorem exists_sortable (n : ℕ) (π : Stack n) : ∃ m, SortableIn n π m := by
  induction n with
  | zero =>
    refine ⟨0, [], rfl, by simp, ?_⟩
    exact Subsingleton.elim _ _
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      refine ⟨0, ?_⟩
      have : π = sorted 1 := by
        ext i
        fin_cases i
        simp [sorted]
      simpa [this] using sortableIn_sorted 1
    · let top := π.symm (Fin.last n)
      let k₁ := (top : ℕ) + 1
      let π₁ := if top = 0 then π else flip (n + 1) k₁ π
      let ks₁ : List ℕ := if top = 0 then [] else [k₁]
      have hk₁ : top ≠ 0 → 2 ≤ k₁ ∧ k₁ ≤ n + 1 := by
        intro htop
        constructor
        · exact Nat.succ_le_succ (Nat.pos_of_ne_zero (fun h => htop (Fin.ext h)))
        · exact Nat.succ_le_of_lt top.isLt
      have hfront : π₁ 0 = Fin.last n := by
        by_cases htop : top = 0
        · have : π 0 = Fin.last n := by
            simpa [top, htop] using π.apply_symm_apply (Fin.last n)
          simp [π₁, htop, this]
        · have hpos := hk₁ htop
          have hrev : revIndex (n + 1) k₁ hpos.2 0 = top := by
            apply Fin.ext
            simp [revIndex, k₁]
          simp [π₁, htop, flip, hpos, Equiv.trans_apply, hrev, top, π.apply_symm_apply]
      let π₂ := if π₁ (Fin.last n) = Fin.last n then π₁ else flip (n + 1) (n + 1) π₁
      let ks₂ : List ℕ := if π₁ (Fin.last n) = Fin.last n then ks₁ else ks₁ ++ [n + 1]
      have hn2 : 2 ≤ n + 1 := Nat.succ_le_succ (Nat.pos_of_ne_zero hn0)
      have hbot : π₂ (Fin.last n) = Fin.last n := by
        by_cases h : π₁ (Fin.last n) = Fin.last n
        · simp [π₂, h]
        · have hrev : revIndex (n + 1) (n + 1) le_rfl (Fin.last n) = 0 := by
            apply Fin.ext
            simp [revIndex, Fin.val_last]
          simp [π₂, h, flip, hn2, Equiv.trans_apply, hrev, hfront]
      obtain ⟨m, ks, hlen, hvalid, hsort⟩ := ih (restrictBottom π₂ hbot)
      refine ⟨ks₂.length + m, ks₂ ++ ks, by simp [hlen], ?_, ?_⟩
      · intro k hk
        rcases List.mem_append.mp hk with hk | hk
        · by_cases hbot₁ : π₁ (Fin.last n) = Fin.last n
          · simp [ks₂, hbot₁] at hk
            by_cases htop : top = 0
            · simp [ks₁, htop] at hk
            · simp [ks₁, htop] at hk
              subst hk
              exact hk₁ htop
          · simp [ks₂, hbot₁] at hk
            rcases hk with hk | hk
            · by_cases htop : top = 0
              · simp [ks₁, htop] at hk
              · simp [ks₁, htop] at hk
                subst hk
                exact hk₁ htop
            · subst hk
              exact ⟨hn2, le_rfl⟩
        · have := hvalid k hk
          exact ⟨this.1, Nat.le_succ_of_le this.2⟩
      · rw [applyFlips_append]
        have hπ₁ : applyFlips (n + 1) π ks₁ = π₁ := by
          by_cases htop : top = 0
          · simp [ks₁, π₁, htop, applyFlips]
          · simp [ks₁, π₁, htop, applyFlips]
        have hπ₂ : applyFlips (n + 1) π ks₂ = π₂ := by
          by_cases hbot₁ : π₁ (Fin.last n) = Fin.last n
          · simp [ks₂, π₂, hbot₁, hπ₁]
          · simp [ks₂, π₂, hbot₁, applyFlips_append, hπ₁, applyFlips]
        rw [hπ₂]
        obtain ⟨hbot', hres⟩ := applyFlips_restrictBottom hbot ks hvalid
        have hsorted : applyFlips (n + 1) π₂ ks = sorted (n + 1) := by
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · rw [hbot']
            simp [sorted]
          · have hresj := congrArg (fun σ : Stack n => (σ j : ℕ)) hres
            have hsortj := congrArg (fun σ : Stack n => (σ j : ℕ)) hsort
            simp [restrictBottom, sorted, Fin.coe_castPred] at hresj hsortj
            simpa [sorted] using hresj.trans hsortj
        exact hsorted

/-- The stack of two pancakes that is out of order is sorted by one flip of the whole stack. -/
@[category API, AMS 5]
theorem pancakeDist_swap_two : pancakeDist 2 (swap (0 : Fin 2) 1) = 1 := by
  have hsort : SortableIn 2 (swap (0 : Fin 2) 1) 1 := by
    refine ⟨[2], rfl, by simp, ?_⟩
    ext i
    fin_cases i
    · simp [applyFlips, flip, sorted, revIndex, swap]
      decide
    · simp [applyFlips, flip, sorted, revIndex, swap]
      decide
  have hle : pancakeDist 2 (swap (0 : Fin 2) 1) ≤ 1 :=
    Nat.sInf_le hsort
  have hne : swap (0 : Fin 2) 1 ≠ sorted 2 := by
    intro h
    have h0 := congrArg (fun π : Stack 2 => π 0) h
    simp [sorted] at h0
  have hpos : pancakeDist 2 (swap (0 : Fin 2) 1) ≠ 0 := by
    intro h0
    have hset : { m | SortableIn 2 (swap (0 : Fin 2) 1) m }.Nonempty := ⟨1, hsort⟩
    have hmem := Nat.sInf_mem hset
    unfold pancakeDist at h0
    rw [h0] at hmem
    obtain ⟨ks, hlen, -, happ⟩ := hmem
    have : ks = [] := List.eq_nil_of_length_eq_zero hlen
    subst this
    exact hne happ
  omega

/--
**The pancake limit problem.**

Does the ratio $p(n)/n$ tend to a limit as $n$ tends to infinity?
-/
@[category research open, question, AMS 5]
theorem pancake_limit_exists :
    ∃ L : ℝ, Tendsto (fun n : ℕ => (pancakeNumber (n + 1) : ℝ) / (n + 1)) atTop (𝓝 L) := by
  sorry

end PancakeLimit
