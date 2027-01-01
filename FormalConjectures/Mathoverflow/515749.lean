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
# Mathoverflow 515749: Finiteness of Heron beanstalks

Start with $\{1,\ldots,n\}$ and repeatedly adjoin the area of any triangle whose side lengths
are already present, whenever that area is a positive integer. Side lengths may be repeated.
The resulting closure $H_n$ is called the Heron beanstalk. For example,
$H_5=\{1,2,3,4,5,6,12\}$, and the closure was originally computed to be finite for every
$n\le 64$.

Subsequent computational work reports that $H_n$ is finite for $n \le 144$ and infinite for
$n \ge 7602$, motivating the open question of determining the least $n \ge 1$ for which $H_n$
is infinite.

*References:*
- [mathoverflow/515749](https://mathoverflow.net/questions/515749).
- Asked by [*Philip Weiss*](https://mathoverflow.net/users/477593/philip-weiss).
- Lean proof of infinitude for $n \ge 7602$:
  [knutimon/heron-beanstalk](https://github.com/knutimon/heron-beanstalk).
- Computational finiteness check for $n \le 144$:
  [heron](https://github.com/knutimon/checkable-open-questions/tree/main/heron).
-/

@[expose] public section

namespace Mathoverflow515749

/-- The Heron beanstalk starting from $\{1,\ldots,n\}$: the least set containing these numbers
and closed under adjoining positive integer areas of nondegenerate triangles, computed by
Heron's formula. -/
inductive HeronBeanstalk (n : ℕ) : ℕ → Prop
  | init (k : ℕ) : 1 ≤ k → k ≤ n → HeronBeanstalk n k
  | area (a b c k : ℕ) : HeronBeanstalk n a → HeronBeanstalk n b → HeronBeanstalk n c →
      a < b + c → b < a + c → c < a + b → 0 < k →
      ((a : ℤ) + b + c) * (-(a : ℤ) + b + c) * ((a : ℤ) - b + c) * ((a : ℤ) + b - c) =
        16 * (k : ℤ) ^ 2 →
      HeronBeanstalk n k

/-- Is the Heron beanstalk $H_n$ finite for every $n\ge1$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_515749 :
    ∀ n : ℕ, 1 ≤ n → {k : ℕ | HeronBeanstalk n k}.Finite := by
  sorry

def mathoverflow_515749.variants.least_infinite.answer : ℕ := sorry

/-- What is the least $n \ge 1$ for which the Heron beanstalk $H_n$ is infinite?
Computational work reports that $H_n$ is finite for $n \le 144$ and infinite for $n \ge 7602$,
placing the answer in $[145, 7602]$. -/
@[category research open, question value, AMS 5 11]
theorem mathoverflow_515749.variants.least_infinite :
    IsLeast {n : ℕ | 1 ≤ n ∧ {k : ℕ | HeronBeanstalk n k}.Infinite}
      mathoverflow_515749.variants.least_infinite.answer := by
  sorry

/-- Every element of a Heron beanstalk is positive. -/
@[category API, AMS 5 11]
theorem heronBeanstalk_pos {n k : ℕ} (h : HeronBeanstalk n k) : 1 ≤ k := by
  cases h with
  | init _ h1 _ => exact h1
  | area _ _ _ _ _ _ _ _ _ _ hk _ => exact hk

/-- The Heron beanstalk $H_0$ is empty. -/
@[category API, AMS 5 11]
theorem heronBeanstalk_zero : {k : ℕ | HeronBeanstalk 0 k} = ∅ := by
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro h
  induction h with
  | init _ h1 h0 => omega
  | area _ _ _ _ _ _ _ _ _ _ _ _ iha _ _ => exact iha

/-- Heron beanstalks are monotone in the initial bound $n$. -/
@[category API, AMS 5 11]
theorem heronBeanstalk_mono {m n k : ℕ} (hmn : m ≤ n) (h : HeronBeanstalk m k) :
    HeronBeanstalk n k := by
  induction h with
  | init k h1 hm => exact HeronBeanstalk.init k h1 (le_trans hm hmn)
  | area a b c k _ _ _ h1 h2 h3 hk hh iha ihb ihc =>
    exact HeronBeanstalk.area a b c k iha ihb ihc h1 h2 h3 hk hh

/-- If $H_m$ is infinite and $m \le n$, then $H_n$ is infinite. -/
@[category API, AMS 5 11]
theorem heronBeanstalk_infinite_of_le {m n : ℕ} (hmn : m ≤ n)
    (h : {k : ℕ | HeronBeanstalk m k}.Infinite) :
    {k : ℕ | HeronBeanstalk n k}.Infinite :=
  h.mono fun _ hk => heronBeanstalk_mono hmn hk

/-- If $H_n$ is finite and $m \le n$, then $H_m$ is finite. -/
@[category API, AMS 5 11]
theorem heronBeanstalk_finite_of_le {m n : ℕ} (hmn : m ≤ n)
    (h : {k : ℕ | HeronBeanstalk n k}.Finite) :
    {k : ℕ | HeronBeanstalk m k}.Finite :=
  h.subset fun _ hk => heronBeanstalk_mono hmn hk

/-- The Heron beanstalk $H_1$ is $\{1\}$. -/
@[category test, AMS 5 11]
theorem heronBeanstalk_one : {k : ℕ | HeronBeanstalk 1 k} = {1} := by
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro h
    induction h with
    | init _ h1 h2 => omega
    | area a b c k _ _ _ _ _ _ _ hh iha ihb ihc =>
      subst iha; subst ihb; subst ihc
      norm_num at hh
      omega
  · rintro rfl
    exact HeronBeanstalk.init 1 le_rfl le_rfl

/-- The Heron beanstalk $H_5$ is $\{1, 2, 3, 4, 5, 6, 12\}$. -/
@[category test, AMS 5 11]
theorem heronBeanstalk_five :
    {k : ℕ | HeronBeanstalk 5 k} = {1, 2, 3, 4, 5, 6, 12} := by
  have hclosed : ∀ a ∈ ([1, 2, 3, 4, 5, 6, 12] : List ℕ),
      ∀ b ∈ ([1, 2, 3, 4, 5, 6, 12] : List ℕ),
      ∀ c ∈ ([1, 2, 3, 4, 5, 6, 12] : List ℕ),
      a < b + c → b < a + c → c < a + b →
      ((a + b + c) * (b + c - a) * (a + c - b) * (a + b - c)) % 16 = 0 →
      ∀ k ∈ List.range 63,
        (a + b + c) * (b + c - a) * (a + c - b) * (a + b - c) = 16 * k ^ 2 →
        k ∈ ([1, 2, 3, 4, 5, 6, 12] : List ℕ) := by decide
  have hmax : ∀ a ∈ ([1, 2, 3, 4, 5, 6, 12] : List ℕ),
      ∀ b ∈ ([1, 2, 3, 4, 5, 6, 12] : List ℕ),
      ∀ c ∈ ([1, 2, 3, 4, 5, 6, 12] : List ℕ),
      (a + b + c) * (b + c - a) * (a + c - b) * (a + b - c) ≤ 62208 := by decide
  have hsub : ∀ k, HeronBeanstalk 5 k → k ∈ ([1, 2, 3, 4, 5, 6, 12] : List ℕ) := by
    intro k h
    induction h with
    | init k h1 h5 =>
      have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
    | area a b c k _ _ _ h1 h2 h3 _ hh iha ihb ihc =>
      have hnat : (a + b + c) * (b + c - a) * (a + c - b) * (a + b - c) = 16 * k ^ 2 := by
        zify [le_of_lt h1, le_of_lt h2, le_of_lt h3]; linear_combination hh
      have hk63 : k < 63 := by have := hmax a iha b ihb c ihc; nlinarith
      exact hclosed a iha b ihb c ihc h1 h2 h3 (by rw [hnat]; omega) k
        (List.mem_range.mpr hk63) hnat
  ext k
  have hmem_iff : k ∈ ({1, 2, 3, 4, 5, 6, 12} : Set ℕ) ↔
      k ∈ ([1, 2, 3, 4, 5, 6, 12] : List ℕ) := by simp
  rw [Set.mem_ofPred_eq, hmem_iff]
  refine ⟨hsub k, fun hk => ?_⟩
  have h6 : HeronBeanstalk 5 6 := HeronBeanstalk.area 3 4 5 6
    (HeronBeanstalk.init 3 (by decide) (by decide)) (HeronBeanstalk.init 4 (by decide) (by decide))
    (HeronBeanstalk.init 5 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  have h12 : HeronBeanstalk 5 12 := HeronBeanstalk.area 5 5 6 12
    (HeronBeanstalk.init 5 (by decide) (by decide)) (HeronBeanstalk.init 5 (by decide) (by decide))
    h6 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact HeronBeanstalk.init 1 (by decide) (by decide)
  · exact HeronBeanstalk.init 2 (by decide) (by decide)
  · exact HeronBeanstalk.init 3 (by decide) (by decide)
  · exact HeronBeanstalk.init 4 (by decide) (by decide)
  · exact HeronBeanstalk.init 5 (by decide) (by decide)
  · exact h6
  · exact h12

/-- The Heron beanstalk $H_5$ is finite. -/
@[category test, AMS 5 11]
theorem heronBeanstalk_five_finite : {k : ℕ | HeronBeanstalk 5 k}.Finite := by
  rw [heronBeanstalk_five]
  exact Set.toFinite _

end Mathoverflow515749
