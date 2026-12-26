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
# Conjecture 20.54

by A. A. Makhnev and D. O. Revin

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 20.54.
-/

@[expose] public section

namespace Kourovka.«20.54»

/-- A finite graph $\Gamma$ is *distance-regular with intersection array*
$\{b_0, b_1, \ldots, b_{d-1}; c_1, c_2, \ldots, c_d\}$ if $\Gamma$ is connected of diameter $d$,
where $d$ is the length of $b$, every vertex has degree $b_0$, and for any vertices $u, v$ at
distance $i$ the number of neighbours of $v$ at distance $i - 1$ from $u$ equals $c_i$, while the
number of neighbours of $v$ at distance $i + 1$ from $u$ equals $b_i$. -/
def HasIntersectionArray {V : Type*} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V)
    [DecidableRel Γ.Adj] (b c : List ℕ) : Prop :=
  b.length = c.length ∧ Γ.Connected ∧ Γ.diam = b.length ∧
    (∀ v : V, Γ.degree v = b.getD 0 0) ∧
    ∀ u v : V, ∀ i < b.length,
      Γ.dist u v = i + 1 →
        ((Γ.neighborFinset v).filter fun w => Γ.dist u w = i).card = c.getD i 0 ∧
        ((Γ.neighborFinset v).filter fun w => Γ.dist u w = i + 2).card = b.getD (i + 1) 0

/--
A distance-regular graph of diameter $3$ with the second eigenvalue $\theta_1 = a_3$ is called a
Shilla graph. For a Shilla graph $\Gamma$ the number $a = a_3$ divides $k$ and we set
$b = b(\Gamma) = k / a$. There are $12$ feasible intersection arrays of Shilla graphs with
$b = 3$. At present it is proved that a Shilla graph with $b = 3$ has intersection array
$\{12, 10, 3; 1, 3, 8\}$ (Doro graph), $\{12, 10, 5; 1, 1, 8\}$ (nonisotropic unitary graph for
$q = 4$), or $\{15, 12, 6; 1, 2, 10\}$.

Does the graph with intersection array $\{15, 12, 6; 1, 2, 10\}$ exist?
-/
@[category research open, question, AMS 5 20]
theorem kourovka_20_54 :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (Γ : SimpleGraph V)
      (_ : DecidableRel Γ.Adj), HasIntersectionArray Γ [15, 12, 6] [1, 2, 10] := by
  sorry

end Kourovka.«20.54»
