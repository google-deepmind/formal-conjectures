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
# Asymptotic density of the Ulam sequence

The Ulam sequence $(U_n)_{n \ge 1}$ is defined by $U_1 = 1$, $U_2 = 2$, and for $n \ge 3$, $U_n$
is the smallest integer strictly greater than $U_{n-1}$ that can be written as $U_i + U_j$ for a
unique pair of indices $1 \le i < j < n$.

Ulam introduced this sequence in 1964 and conjectured that it has zero density, whereas numerical
evidence suggests that the set $U = \{U_n : n \ge 1\}$ has positive asymptotic density around
$0.07398$. Whether $U$ has positive asymptotic density remains open.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Ulam_number)
- [OEIS A002858](https://oeis.org/A002858)
- S. M. Ulam, *Problems in Modern Mathematics*, Interscience, 1964.
-/

@[expose] public section

namespace UlamNumber

/-- `countSumPairs l m` counts the number of index pairs `i < j` with `l[i] + l[j] = m`. -/
def countSumPairs : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: as, m => as.countP (fun b => a + b == m) + countSumPairs as m

/-- Search for the smallest integer `≥ m` that can be written uniquely as a sum of two distinct
terms in `prev`, stopping after at most `fuel` increments. -/
def nextUlamAux (prev : List ℕ) (m : ℕ) : ℕ → ℕ
  | 0 => m
  | fuel + 1 =>
    if countSumPairs prev m = 1 then m
    else nextUlamAux prev (m + 1) fuel

/-- Given the prefix `[U_k, U_{k-1}, ..., U_1]` of the Ulam sequence in reverse order, compute the
next Ulam number `U_{k+1}`. -/
def nextUlam : List ℕ → ℕ
  | last :: secondLast :: rest =>
    nextUlamAux (last :: secondLast :: rest) (last + 1) (secondLast - 1)
  | _ => 0

/-- The first `n` terms of the Ulam sequence in reverse order: `[U_n, U_{n-1}, ..., U_1]`. -/
def ulamRevPrefix : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | 2 => [2, 1]
  | n + 3 =>
    let prev := ulamRevPrefix (n + 2)
    nextUlam prev :: prev

/-- The `n`-th Ulam number (1-indexed): `ulam 1 = 1`, `ulam 2 = 2`, `ulam 3 = 3`, `ulam 4 = 4`,
`ulam 5 = 6`, ..., with `ulam 0 = 0` by convention. -/
def ulam : ℕ → ℕ
  | 0 => 0
  | n + 1 => (ulamRevPrefix (n + 1)).headD 0

/-- The set of all Ulam numbers $\{U_n : n \ge 1\}$. -/
def ulamSet : Set ℕ := {m | ∃ n ≥ 1, ulam n = m}

/-- The first ten Ulam numbers match OEIS A002858. -/
@[category test, AMS 11]
theorem ulamRevPrefix_ten :
    (ulamRevPrefix 10).reverse = [1, 2, 3, 4, 6, 8, 11, 13, 16, 18] := by
  decide

/-- Check initial values of `ulam`. -/
@[category test, AMS 11]
theorem ulam_initial_values :
    ulam 1 = 1 ∧ ulam 2 = 2 ∧ ulam 3 = 3 ∧ ulam 4 = 4 ∧
    ulam 5 = 6 ∧ ulam 6 = 8 ∧ ulam 7 = 11 := by
  decide

/-- For every `n ≥ 2`, `ulam (n + 1)` is the smallest integer strictly greater than `ulam n`
that can be written as a sum of two distinct earlier terms in exactly one way. -/
@[category test, AMS 11]
theorem ulam_spec (n : ℕ) (hn : 2 ≤ n) :
    ulam n < ulam (n + 1) ∧
    countSumPairs (ulamRevPrefix n) (ulam (n + 1)) = 1 ∧
    ∀ m, ulam n < m → m < ulam (n + 1) → countSumPairs (ulamRevPrefix n) m ≠ 1 := by
  have countSumPairs_eq_zero_of_lt : ∀ {l : List ℕ} {m : ℕ},
      (∀ x ∈ l, ∀ y ∈ l, x + y < m) → countSumPairs l m = 0 := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons x xs ih =>
      intro m h
      rw [countSumPairs]
      have h1 : xs.countP (fun y => x + y == m) = 0 := by
        rw [List.countP_eq_zero]
        intro y hy
        have := h x (by simp) y (by simp [hy])
        simp only [beq_iff_eq]
        omega
      have h2 : countSumPairs xs m = 0 :=
        ih (fun u hu v hv => h u (by simp [hu]) v (by simp [hv]))
      rw [h1, h2]
  have countSumPairs_max_two : ∀ (a b : ℕ) (rest : List ℕ),
      List.Pairwise (· > ·) (a :: b :: rest) →
      countSumPairs (a :: b :: rest) (a + b) = 1 := by
    intro a b rest h
    rw [countSumPairs]
    have hpw := List.pairwise_cons.mp h
    have hpw2 := List.pairwise_cons.mp hpw.2
    have hrest : rest.countP (fun y => a + y == a + b) = 0 := by
      rw [List.countP_eq_zero]
      intro y hy
      have := hpw2.1 y hy
      simp only [beq_iff_eq]
      omega
    have hhead : (b :: rest).countP (fun y => a + y == a + b) = 1 := by
      simp [hrest]
    have htail : countSumPairs (b :: rest) (a + b) = 0 := by
      apply countSumPairs_eq_zero_of_lt
      intro x hx y hy
      have hxa : x < a := hpw.1 x hx
      have hyb : y ≤ b := by
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact le_rfl
        · exact le_of_lt (hpw2.1 y hy')
      omega
    rw [hhead, htail]
  have nextUlamAux_spec : ∀ (prev : List ℕ) (m fuel : ℕ),
      m ≤ nextUlamAux prev m fuel ∧
      (∀ k, m ≤ k → k < nextUlamAux prev m fuel → countSumPairs prev k ≠ 1) ∧
      (countSumPairs prev (m + fuel) = 1 →
        countSumPairs prev (nextUlamAux prev m fuel) = 1) := by
    intro prev m fuel
    induction fuel generalizing m with
    | zero =>
      simp only [nextUlamAux, Nat.add_zero]
      exact ⟨le_rfl, fun k hk1 hk2 => by omega, id⟩
    | succ fuel ih =>
      simp only [nextUlamAux]
      split_ifs with h
      · exact ⟨le_rfl, fun k hk1 hk2 => by omega, fun _ => h⟩
      · have ⟨h1, h2, h3⟩ := ih (m + 1)
        refine ⟨by omega, ?_, ?_⟩
        · intro k hk1 hk2
          by_cases hkm : k = m
          · subst hkm; exact h
          · exact h2 k (by omega) hk2
        · intro hmax
          apply h3
          have heq : m + 1 + fuel = m + (fuel + 1) := by omega
          rw [heq]
          exact hmax
  have ulamRevPrefix_length : ∀ m : ℕ, (ulamRevPrefix m).length = m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases m with _ | _ | _ | j
      · rfl
      · rfl
      · rfl
      · simp [ulamRevPrefix, ih (j + 2) (by omega)]
  have ulamRevPrefix_inv : ∀ m : ℕ,
      List.Pairwise (· > ·) (ulamRevPrefix m) ∧ ∀ x ∈ ulamRevPrefix m, 0 < x := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases m with _ | _ | _ | j
      · simp [ulamRevPrefix]
      · simp [ulamRevPrefix]
      · decide
      · have ⟨hpw, hpos⟩ := ih (j + 2) (by omega)
        have hlen : (ulamRevPrefix (j + 2)).length = j + 2 := ulamRevPrefix_length (j + 2)
        simp only [ulamRevPrefix]
        cases hprev : ulamRevPrefix (j + 2) with
        | nil => rw [hprev] at hlen; simp at hlen
        | cons last rest =>
          cases rest with
          | nil => rw [hprev] at hlen; simp at hlen
          | cons secondLast tail =>
            simp only [nextUlam]
            have hlt : last < nextUlamAux (last :: secondLast :: tail) (last + 1) (secondLast - 1) := by
              have := (nextUlamAux_spec (last :: secondLast :: tail) (last + 1) (secondLast - 1)).1
              omega
            rw [hprev] at hpw hpos
            refine ⟨?_, ?_⟩
            · rw [List.pairwise_cons]
              refine ⟨?_, hpw⟩
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact hlt
              · have := (List.pairwise_cons.mp hpw).1 x hx'
                omega
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · omega
              · exact hpos x hx'
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have ⟨hpw, hpos⟩ := ulamRevPrefix_inv (k + 2)
  have hlen : (ulamRevPrefix (k + 2)).length = k + 2 := ulamRevPrefix_length (k + 2)
  have hu_succ : ulam (k + 3) = nextUlam (ulamRevPrefix (k + 2)) := rfl
  rw [hu_succ]
  cases hprev : ulamRevPrefix (k + 2) with
  | nil => rw [hprev] at hlen; simp at hlen
  | cons last rest =>
    cases rest with
    | nil => rw [hprev] at hlen; simp at hlen
    | cons secondLast tail =>
      have hu : ulam (k + 2) = last := by
        show (ulamRevPrefix (k + 2)).headD 0 = last
        rw [hprev]
        rfl
      rw [hu]
      simp only [nextUlam]
      rw [hprev] at hpw hpos
      have hsec_pos : 0 < secondLast := hpos secondLast (by simp)
      have hsum : last + 1 + (secondLast - 1) = last + secondLast := by omega
      have hmax : countSumPairs (last :: secondLast :: tail) (last + 1 + (secondLast - 1)) = 1 := by
        rw [hsum]
        exact countSumPairs_max_two last secondLast tail hpw
      have hspec := nextUlamAux_spec (last :: secondLast :: tail) (last + 1) (secondLast - 1)
      exact ⟨by omega, hspec.2.2 hmax, fun m hm1 hm2 => hspec.2.1 m (by omega) hm2⟩

/--
Does the set $U = \{U_n : n \ge 1\}$ of Ulam numbers have positive asymptotic density, i.e., does
there exist $d > 0$ such that $\lim_{N \to \infty} |U \cap [1, N]| / N = d$?
-/
@[category research open, question, AMS 11]
theorem ulam_positive_asymptotic_density :
    ∃ d : ℝ, 0 < d ∧
      Filter.Tendsto (fun N : ℕ => ((ulamSet ∩ Set.Icc 1 N).ncard : ℝ) / N)
        Filter.atTop (nhds d) := by
  sorry

end UlamNumber
