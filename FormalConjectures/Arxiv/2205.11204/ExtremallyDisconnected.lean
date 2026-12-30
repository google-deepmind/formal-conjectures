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
# Extremally disconnected spaces and paracompactness

*Reference:* [arxiv/2205.11204](https://arxiv.org/abs/2205.11204)
**Problems on $\beta\mathbb{N}$**
by *Klaas Pieter Hart, Jan van Mill*

The question number is that of version 5.

* [KuPa79] Kunen, K. and Parsons, L., *Projective covers of ordinal subspaces*.
  Topology Proc. 3 (1978), no. 2, 407–428 (1979).
* [vD79] van Douwen, E. K., *A basically disconnected normal space $\Phi$ with
  $|\beta\Phi - \Phi| = 1$*. Canadian J. Math. 31 (1979), no. 5, 911–914.
-/

@[expose] public section

namespace Arxiv.«2205.11204»

/--
Question 43. Is there an extremally disconnected normal locally compact space that is not
paracompact?

Van Douwen attributes this question to Grant Woods [vD79]. Normal spaces are Hausdorff here. The
answer is yes if there is a weakly compact cardinal [KuPa79]. The statement has no additional
set-theoretic hypotheses.
-/
@[category research open, question, AMS 3 54]
theorem question_43 :
    ∃ (X : Type) (_ : TopologicalSpace X), T2Space X ∧ ExtremallyDisconnected X ∧
      NormalSpace X ∧ LocallyCompactSpace X ∧ ¬ ParacompactSpace X := by
  sorry

end Arxiv.«2205.11204»
