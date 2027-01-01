/-
Copyright 2027 The Formal Conjectures Authors.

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
# Function Digraphs of Quadratic Maps Modulo p

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Authors: Christie L. Gilbert, Joseph D. Kolesar, Clifford A. Reiter, and John D. Storey.
Origin: [Lafayette College REU 1996](https://math.lafayette.edu/opportunities/reu/publications/).
Reference: C. L. Gilbert, J. D. Kolesar, C. A. Reiter, and J. D. Storey, *Function digraphs of
quadratic maps modulo p*, Fibonacci Quart. **39** (2001), no. 1, 32-49.
-/

@[expose] public section

namespace REUF2F.Gilbert2001Function
/-- **Conjecture C** (Quadratic Digraph Isomorphism Conjecture; Section 4, p. 41). Over an odd
prime field, distinct canonical quadratic maps have isomorphic function digraphs only for the
parameter pair 11, 14 modulo 17.

Graph isomorphism is expressed by permutation conjugacy, as in Theorem 2 of the source. -/
@[category research open, AMS 11 37]
theorem conjecture_c {p : ℕ} (hp : p.Prime) (hodd : Odd p) (a b : ZMod p) :
    (∃ e : Equiv.Perm (ZMod p),
      Function.Semiconj e (fun x ↦ x ^ 2 + a) (fun x ↦ x ^ 2 + b)) ↔
      a = b ∨
        (p = 17 ∧ ((a = 11 ∧ b = 14) ∨ (a = 14 ∧ b = 11))) := by
  sorry

end REUF2F.Gilbert2001Function
