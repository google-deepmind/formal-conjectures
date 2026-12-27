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
$n$. It is not known whether $p(n)/n$ converges. The question whether this ratio converges is
posed here as a separate question; West's list asks instead for the worst-case flip count at a
fixed size [West].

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
