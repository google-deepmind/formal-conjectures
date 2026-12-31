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

public import FormalConjecturesUtil.Attributes.Basic
public import Mathlib

/-!
# Permutation stability

The normalized Hamming distance on symmetric groups and almost-homomorphisms, shared by
Kourovka Problems 21.83--21.85.

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52).
-/

@[expose] public section

open Filter
open scoped Topology

namespace PermutationStability

/--
The normalized Hamming distance
$d_n(\sigma, \tau) = \frac{1}{n} \cdot |\{x \in \{1, \ldots, n\} \mid \sigma(x) \ne \tau(x)\}|$
on the symmetric group $S_n$, realized as `Equiv.Perm (Fin n)`.
-/
noncomputable def permDist (n : ℕ) (σ τ : Equiv.Perm (Fin n)) : ℝ :=
  ((Finset.univ.filter fun x => σ x ≠ τ x).card : ℝ) / n

/--
An *almost-homomorphism* of $G$ is a sequence of set-theoretic maps $f_n : G \to S_n$ such that
$d_n(f_n(g) f_n(h), f_n(gh)) \to 0$ as $n \to \infty$ for all $g, h \in G$.
-/
def IsAlmostHomomorphism (G : Type*) [Group G] (f : ∀ n, G → Equiv.Perm (Fin n)) : Prop :=
  ∀ g h : G, Tendsto (fun n => permDist n (f n g * f n h) (f n (g * h))) atTop (𝓝 0)

end PermutationStability
