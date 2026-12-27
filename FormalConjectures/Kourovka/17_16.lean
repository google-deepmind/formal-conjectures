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
# Problem 17.16

by V. G. Bardakov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 17.16.
- S. Bigelow, *Braid groups are linear*, J. Amer. Math. Soc. **14** (2001), 471–486.
-/

@[expose] public section

namespace Kourovka.«17.16»

/-- A group is linear if it embeds into $\mathrm{GL}_d(K)$ for some $d$ and some field $K$. -/
def IsLinear (G : Type) [Group G] : Prop :=
  ∃ (K : Type) (_ : Field K) (d : ℕ) (f : G →* GL (Fin d) K), Function.Injective f

/--
Let $A$ be an Artin group of finite type, that is, the corresponding Coxeter group is finite.
It is known that $A$ is linear. Is the automorphism group $\operatorname{Aut}(A)$ also linear?

An affirmative answer is known when $A$ is a braid group.
-/
@[category research open, question, AMS 20]
theorem kourovka_17_16 :
    ∀ (n : ℕ) (M : CoxeterMatrix (Fin n)), Finite M.Group →
      IsLinear (MulAut (ArtinTitsGroup.ofMatrix M)) := by
  sorry

end Kourovka.«17.16»
