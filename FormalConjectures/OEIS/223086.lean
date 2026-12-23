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
# Trajectory of $64$ under the map $n \to \text{A006368}(n)$

The map is given by
$$f(n) = \begin{cases}
3n/2 & \text{if } n \equiv 0 \pmod 2, \\
(3n+1)/4 & \text{if } n \equiv 1 \pmod 4, \\
(3n-1)/4 & \text{if } n \equiv 3 \pmod 4.
\end{cases}$$

*References:*
- [A223086](https://oeis.org/A223086)
-/

@[expose] public section

namespace OeisA223086

/-- The map $f(n) = 3n/2$ if $n$ is even, $(3n+1)/4$ if $n \equiv 1 \pmod 4$, and
$(3n-1)/4$ if $n \equiv 3 \pmod 4$. -/
def step (k : ℕ) : ℕ :=
  if k % 2 = 0 then
    (3 * k) / 2
  else if k % 4 = 1 then
    (3 * k + 1) / 4
  else
    (3 * k - 1) / 4

/-- Trajectory of $64$ under the map `step`, indexed from $n = 1$. -/
def a (n : ℕ) : ℕ :=
  Nat.iterate step (n - 1) 64

@[category test, AMS 11]
theorem a_1 : a 1 = 64 := by rfl

@[category test, AMS 11]
theorem a_2 : a 2 = 96 := by rfl

@[category test, AMS 11]
theorem a_3 : a 3 = 144 := by rfl

@[category test, AMS 11]
theorem a_4 : a 4 = 216 := by rfl

@[category test, AMS 11]
theorem a_5 : a 5 = 324 := by rfl

@[category test, AMS 11]
theorem a_8 : a 8 = 547 := by rfl

@[category test, AMS 11]
theorem a_9 : a 9 = 410 := by rfl

/-- The three branches have disjoint images modulo $3$. -/
@[category API, AMS 11]
theorem step_injective : Function.Injective step := by
  intro i j h
  unfold step at h
  split_ifs at h <;> omega

/-- Since the step is injective, any collision forces a return to the initial value.
The index restriction matters because $a(0) = a(1)$. -/
@[category test, AMS 11]
theorem injective_iff_no_return :
    (∀ i j : ℕ, 0 < i → 0 < j → a i = a j → i = j) ↔
      ∀ k : ℕ, 0 < k → step^[k] 64 ≠ 64 := by
  constructor
  · intro h k hk he
    have := h (k + 1) 1 (by omega) (by decide) he
    omega
  · intro h i j hi hj he
    unfold a at he
    have h₁ := Function.iterate_cancel step_injective he
    have h₂ := Function.iterate_cancel step_injective he.symm
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (h (j - 1 - (i - 1)) (by omega) h₂).elim
    · exact hij
    · exact (h (i - 1 - (j - 1)) (by omega) h₁).elim

open Filter in
/-- Not closing on itself is equivalent to eventually leaving every bounded set. -/
@[category test, AMS 11]
theorem injective_iff_tendsto :
    (∀ i j : ℕ, 0 < i → 0 < j → a i = a j → i = j) ↔ Tendsto a atTop atTop := by
  constructor
  · intro h
    have hinj : Function.Injective (fun i : ℕ => a (i + 1)) :=
      fun i j he => Nat.succ.inj (h (i + 1) (j + 1) (by omega) (by omega) he)
    apply tendsto_atTop.2
    intro b
    obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_atTop.1 hinj.nat_tendsto_atTop b)
    refine eventually_atTop.2 ⟨N + 1, fun i hi => ?_⟩
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ i)] using hN (i - 1) (by omega)
  · intro h
    apply injective_iff_no_return.mpr
    intro k hk he
    obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_atTop.1 h 65)
    have hper : Function.IsPeriodicPt step k 64 := he
    have hret : a (k * N + 1) = 64 := (hper.mul_const N).eq
    have := hN (k * N + 1) (by nlinarith)
    omega

/--
It is conjectured that this trajectory does not close on itself.
-/
@[category research open, AMS 11]
theorem conjecture (i j : ℕ) (hi : 0 < i) (hj : 0 < j) (h : a i = a j) : i = j := by
  sorry

end OeisA223086
