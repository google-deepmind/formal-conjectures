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
# Integrals of power towers

*Reference:* [mathoverflow/324203](https://mathoverflow.net/questions/324203)
asked by user [*Vladimir Reshetnikov*](https://mathoverflow.net/users/9550/vladimir-reshetnikov)

$\mathcal{S}_n$ is the set of functions of $x \in [0,1]$ built from $n$ copies of $x$ using
exponentiation and parentheses, where expressions giving the same function on $[0,1]$ are
identified (with $0^0 = 1$). Integrate every function in $\mathcal{S}_n$ over $[0,1]$, sort the
results, rescale their indices to $[0,1]$ and join consecutive points by segments.

The source takes the value at $x = 0$ to be the right limit. We compare and integrate functions on
$(0,1]$: two expressions agree on $[0,1]$ iff they agree on $(0,1]$, and one point does not change
an integral. The sorted integrals $v_0 \le \dots \le v_{N-1}$, $N = |\mathcal{S}_n|$, are placed at
abscissae $i / (N - 1)$; for $N = 1$ the graph is the constant $v_0$.
-/

@[expose] public section

namespace Mathoverflow324203

/-- A parenthesized power tower built from copies of the variable. -/
inductive Tower
  | var : Tower
  | pow : Tower → Tower → Tower

namespace Tower

/-- The number of copies of $x$ in a tower. -/
def size : Tower → ℕ
  | var => 1
  | pow a b => size a + size b

/-- The real function given by a tower. -/
noncomputable def eval : Tower → ℝ → ℝ
  | var => fun x => x
  | pow a b => fun x => eval a x ^ eval b x

end Tower

/-- The domain $(0,1]$. -/
abbrev Dom := Set.Ioc (0 : ℝ) 1

/-- $\mathcal{S}_n$: the functions on $(0,1]$ given by towers with $n$ copies of $x$. -/
def S (n : ℕ) : Set (Dom → ℝ) :=
  {f | ∃ t : Tower, t.size = n ∧ f = fun x : Dom => t.eval (x : ℝ)}

open Classical in
/-- $\mathcal{S}_n$ as a finite set (it is always finite). -/
noncomputable def SFinset (n : ℕ) : Finset (Dom → ℝ) :=
  if h : (S n).Finite then h.toFinset else ∅

open Classical in
/-- The integral over $(0,1]$ of a function on $(0,1]$. -/
noncomputable def integral01 (f : Dom → ℝ) : ℝ :=
  ∫ x in Set.Ioc (0 : ℝ) 1, (if h : x ∈ Set.Ioc (0 : ℝ) 1 then f ⟨x, h⟩ else 0)

/-- The sorted list of the integrals of the functions in $\mathcal{S}_n$. -/
noncomputable def sortedIntegrals (n : ℕ) : List ℝ :=
  ((SFinset n).val.map integral01).sort (· ≤ ·)

/-- The rescaled polygonal graph through the points $(i / (N - 1), v_i)$. -/
noncomputable def graph (n : ℕ) (s : ℝ) : ℝ :=
  let L := sortedIntegrals n
  let N := L.length
  if N ≤ 1 then L.getD 0 0 else
    let pos := s * ((N : ℝ) - 1)
    let i := ⌊pos⌋₊
    let θ := pos - i
    L.getD i 0 + θ * (L.getD (i + 1) (L.getD i 0) - L.getD i 0)

@[category test, AMS 26]
theorem size_x_pow_x : (Tower.pow .var .var).size = 2 := rfl

@[category test, AMS 26]
theorem eval_x_pow_x (x : ℝ) : (Tower.pow .var .var).eval x = x ^ x := rfl

/--
Does the sequence of graphs converge at every point of $[0,1]$?
-/
@[category research open, question, AMS 26]
theorem graph_converges :
    ∃ g : ℝ → ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Filter.Tendsto (fun n => graph n s) Filter.atTop (nhds (g s)) := by
  sorry

/--
Do the graphs converge at every point of $[0,1]$ to a limiting curve that is continuous on
$[0,1]$?
-/
@[category research open, question, AMS 26]
theorem graph_converges_continuous :
    ∃ g : ℝ → ℝ, ContinuousOn g (Set.Icc 0 1) ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Filter.Tendsto (fun n => graph n s) Filter.atTop (nhds (g s)) := by
  sorry

end Mathoverflow324203
