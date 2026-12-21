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
import Witness

-- Audit interface written directly in the quantifier order of the source.
example :
    ∃ diamond : Fin 377 → Fin 377 → Fin 377,
      (∀ x y, x = diamond y (diamond x (diamond (diamond y x) y))) ∧
      ¬ (∀ x, x = diamond (diamond (diamond x x) x) x) :=
  E677.counterexample

example (h :
    ∀ (T : Type) (diamond : T → T → T),
      (∃ n : Nat, ∃ f : Fin n → T, ∀ t, ∃ i, f i = t) →
      (∀ x y, x = diamond y (diamond x (diamond (diamond y x) y))) →
      ∀ x, x = diamond (diamond (diamond x x) x) x) : False :=
  E677.not255 (h (Fin 377) E677.op ⟨377, id, fun t => ⟨t, rfl⟩⟩ E677.eq677)
