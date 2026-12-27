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
# Problem 21.133

by M. Trombetti

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.133.
-/

@[expose] public section

namespace Kourovka.«21.133»

/--
Does a group need to have a subnormal abelian series if every countable subgroup of it has such
a series?

A subnormal series is finite: it is a finite chain
$\{1\} = H_0 \leqslant H_1 \leqslant \dots \leqslant H_n = G$ in which each $H_i$ is normal in
$H_{i+1}$ ([Encyclopedia of Mathematics, *Subnormal series*](https://encyclopediaofmath.org/wiki/Subnormal_series)).
A group has a finite subnormal series with abelian factors if and only if it is solvable, so the
question asks whether solvability is countably recognizable.

The answer is yes: solvability is countably recognizable, as recorded in the introduction of
[M. Brescia, B. G. Di Siena, E. Ingrosso, M. Trombetti, *The group class SJ is not countably
recognizable*, arXiv:2610.05415](https://arxiv.org/abs/2610.05415).
-/
@[category research solved, question, AMS 20]
theorem kourovka_21_133 :
    ∀ (G : Type) (_ : Group G),
      (∀ H : Subgroup G, Countable H → Group.IsSolvable H) →
        Group.IsSolvable G := by
  sorry

/-- Every abelian group is solvable. -/
@[category test, AMS 20]
theorem isSolvable_of_comm {G : Type*} [CommGroup G] : Group.IsSolvable G :=
  inferInstance

/-- The trivial group is solvable. -/
@[category test, AMS 20]
theorem isSolvable_punit : Group.IsSolvable PUnit :=
  inferInstance

/-- Every cyclic group is solvable. -/
@[category test, AMS 20]
theorem isSolvable_of_isCyclic {G : Type*} [Group G] [IsCyclic G] : Group.IsSolvable G :=
  letI := IsCyclic.commGroup (α := G)
  inferInstance

end Kourovka.«21.133»
