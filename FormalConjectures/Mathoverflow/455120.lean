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
# Reaching half the classes of a partition of the nonempty subsets

*References:*
- [Fabius Wiesner, MathOverflow 455120](https://mathoverflow.net/questions/455120)
-/

@[expose] public section

namespace Mathoverflow455120

/--
Wiesner's conjecture. Partition the nonempty subsets of $[n]$ into $m$ nonempty
classes. Start by choosing any element, and mark every class containing a set
that contains a chosen element. At each step choose an element of a set in a
marked class that is disjoint from all previously chosen elements, updating the
marks. Stop when no such set remains. Some run marks at least half the classes.
The value of the class map on the empty set is immaterial.
-/
@[category research open, AMS 5]
theorem half_the_classes (n m : ℕ) (hn : 0 < n) (f : Finset (Fin n) → Fin m)
    (hf : ∀ c, ∃ S : Finset (Fin n), S.Nonempty ∧ f S = c) :
    let marked := fun (T : Finset (Fin n)) (c : Fin m) ↦
      ∃ S, f S = c ∧ ¬ Disjoint S T
    ∃ k : ℕ, 0 < k ∧ ∃ x : Fin k ↪ Fin n,
      let chosen := fun i : ℕ ↦ (Finset.univ.filter fun j : Fin k ↦ j.val < i).image x
      (∀ i : Fin k, 0 < i.val → ∃ S : Finset (Fin n), x i ∈ S ∧ Disjoint S (chosen i.val) ∧
        marked (chosen i.val) (f S)) ∧
      (∀ S : Finset (Fin n), S.Nonempty → marked (chosen k) (f S) → ¬ Disjoint S (chosen k)) ∧
      m ≤ 2 * {c | marked (chosen k) c}.ncard := by
  sorry

end Mathoverflow455120
