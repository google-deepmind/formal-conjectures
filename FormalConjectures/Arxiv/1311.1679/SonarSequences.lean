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
# Sonar sequences on $m$ symbols

A sonar sequence has distinct integer differences at each fixed positive lag. The same symbol
may appear more than once. Ruiz, Trujillo and Caicedo conjecture that the maximum length $G(m)$
of a sonar sequence on $m$ symbols satisfies $G(m) \ge m$ for every positive integer $m$.
Any prefix of a sonar sequence is a sonar sequence, so it suffices to ask for length $m$.

*Reference:* D. F. Ruiz, C. A. Trujillo and Y. Caicedo,
[New Constructions of Sonar Sequences](https://arxiv.org/abs/1311.1679),
equation (1) and Section 4, Problem 1.
-/

@[expose] public section

namespace Arxiv.«1311.1679»

/-- The lag and signed change in symbol from position $i$ to position $j$. -/
def displacement {m n : ℕ} (f : Fin n → Fin m) (i j : Fin n) : ℤ × ℤ :=
  ((j.val : ℤ) - i.val, ((f j).val : ℤ) - (f i).val)

/-- At any fixed positive lag the signed symbol differences are pairwise distinct. -/
def IsSonarSequence {m n : ℕ} (f : Fin n → Fin m) : Prop :=
  ∀ i j k l : Fin n, i < j → k < l →
    displacement f i j = displacement f k l → i = k ∧ j = l

instance {m n : ℕ} (f : Fin n → Fin m) : Decidable (IsSonarSequence f) := by
  unfold IsSonarSequence
  infer_instance

/-- Restricting a sonar sequence to its first $k$ positions preserves the difference condition. -/
@[category API, AMS 5 94]
theorem IsSonarSequence.prefix {m n k : ℕ} {f : Fin n → Fin m}
    (hf : IsSonarSequence f) (hk : k ≤ n) :
    IsSonarSequence (fun i : Fin k => f (Fin.castLE hk i)) := by
  intro i j u v hij huv hd
  obtain ⟨hi, hj⟩ := hf (Fin.castLE hk i) (Fin.castLE hk j)
    (Fin.castLE hk u) (Fin.castLE hk v) hij huv hd
  exact ⟨Fin.ext (congrArg (@Fin.val n) hi), Fin.ext (congrArg (@Fin.val n) hj)⟩

/-- At $m=0$ the empty word satisfies the definition vacuously. -/
@[category test, AMS 5 94]
theorem empty_word : IsSonarSequence (id : Fin 0 → Fin 0) := by decide

/-- The least admissible alphabet has one symbol. -/
@[category test, AMS 5 94]
theorem singleton_word : IsSonarSequence (id : Fin 1 → Fin 1) := by decide

/-- Repeated symbols are allowed. -/
@[category test, AMS 5 94]
theorem repeated_symbol : IsSonarSequence (![0, 0, 1] : Fin 3 → Fin 3) := by decide

/-- The differences $2$ and $-1$ are distinct even though they agree modulo three. -/
@[category test, AMS 5 94]
theorem ordinary_differences : IsSonarSequence (![0, 2, 1] : Fin 3 → Fin 3) := by decide

/-- Truncating negative differences would identify $-2$ with $0$. -/
@[category test, AMS 5 94]
theorem negative_difference : IsSonarSequence (![2, 0, 0] : Fin 3 → Fin 3) := by decide

/-- The word $(0,1,2)$ repeats the difference $1$ at lag one. -/
@[category test, AMS 5 94]
theorem repeated_difference : ¬ IsSonarSequence (id : Fin 3 → Fin 3) := by decide

/-- For every positive $m$ there is a sonar sequence of length $m$ on $m$ symbols. -/
@[category research open, AMS 5 94]
theorem sonar_sequence_conjecture (m : ℕ) (hm : 0 < m) :
    ∃ f : Fin m → Fin m, IsSonarSequence f := by
  sorry

end Arxiv.«1311.1679»
