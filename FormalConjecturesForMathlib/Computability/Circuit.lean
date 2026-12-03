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

public import FormalConjecturesForMathlib.Computability.Complexity
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Polynomial-size Boolean circuits

Straight-line circuits over constants, inputs, negation, conjunction, and disjunction.
`InPPoly` is the class of decision problems decided by a polynomial-size family of such
circuits, the class usually written $P/\mathrm{poly}$.

The gate list is the circuit. Its length counts every instruction, including constants and
inputs. Reading a wire past the end of the list yields `false`.
-/

@[expose] public section

namespace ComplexityTheory

/-- One instruction of a straight-line Boolean circuit. -/
inductive CircuitGate
  | const (b : Bool)
  | input (i : ℕ)
  | not (a : ℕ)
  | and (a b : ℕ)
  | or (a b : ℕ)

/-- Evaluate one gate against the input and the values of earlier gates. -/
def circuitEvalOne {n : ℕ} (inp : Fin n → Bool) (acc : List Bool) : CircuitGate → Bool
  | .const b => b
  | .input i => if h : i < n then inp ⟨i, h⟩ else false
  | .not a => !(acc.getD a false)
  | .and a b => acc.getD a false && acc.getD b false
  | .or a b => acc.getD a false || acc.getD b false

def circuitValuesAux {n : ℕ} (inp : Fin n → Bool) : List Bool → List CircuitGate → List Bool
  | acc, [] => acc
  | acc, g :: gs => circuitValuesAux inp (acc ++ [circuitEvalOne inp acc g]) gs

/-- The value of every gate, in order. -/
def circuitValues {n : ℕ} (inp : Fin n → Bool) (gs : List CircuitGate) : List Bool :=
  circuitValuesAux inp [] gs

/-- The Boolean carried by wire `i`. -/
def circuitEvalAt {n : ℕ} (inp : Fin n → Bool) (gs : List CircuitGate) (i : ℕ) : Bool :=
  (circuitValues inp gs).getD i false

/--
Languages decided by a polynomial-size family of straight-line Boolean circuits.

For each input length `n` there is a gate list of length at most `q.eval n` and an output
wire that agrees with the language on every input of that length.
-/
def InPPoly : DecisionComplexityClass :=
  { L |
    ∃ q : Polynomial ℕ, ∀ n : ℕ,
      ∃ gs : List CircuitGate, ∃ out : ℕ,
        out < gs.length ∧
        gs.length ≤ q.eval n ∧
        ∀ inp : Fin n → Bool, circuitEvalAt inp gs out = L (List.ofFn inp) }

end ComplexityTheory
