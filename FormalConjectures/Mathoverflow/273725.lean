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
# MathOverflow 273725: Strong difference of skew-adjoint and positive self-adjoint operators

Let $H$ be a complex Hilbert space, let $A$ be an unbounded skew-adjoint operator ($A^* = -A$), let
$P$ be an unbounded positive self-adjoint operator ($P^* = P$ and $\mathrm{Re}\langle x, P x\rangle
\ge 0$), and assume that $D = \mathcal{D}(A) \cap \mathcal{D}(P)$ is a common dense core for both
$A$ and $P$ ($\overline{A|_D} = A$ and $\overline{P|_D} = P$). André Henriques asked whether the
strong sum $T = \overline{(A - P)|_D}$ is necessarily maximally dissipative (so that by the
Lumer–Phillips theorem it generates a strongly continuous contraction semigroup on $H$), and, if
not, what extra assumptions suffice. As observed in the comments by Christian Remling and the
author, dissipativity $\mathrm{Re}\langle x, T x\rangle \le 0$ holds automatically, so the open
question is the Lumer–Phillips range condition $\mathrm{ran}(I - T) = H$.

The answer is negative: a closed-form staggered $2 \times 2$ block construction on
$\ell^2(\mathbb{N}, \mathbb{C})$ (with $a_k = 4^{k+1} - 3$, $d_k = 4^{k+1} - 2$, and
$b_k = 2(4^{k+1} - 1)$, lifted unitarily to every universe `Type u`) gives genuinely unbounded $A$
and $P$ sharing $D$ as a common dense core such that $T = \overline{(A - P)|_D}$ is closable and
dissipative yet has a one-dimensional deficiency line $(\mathrm{ran}(I - T))^\perp = \mathbb{C} v$
($v_{2k} = 2^{-k}$, $v_{2k+1} = i\,2^{-k}$, $\|v\|^2 = 8/3$) and fails surjectivity of $\mu I - T$
for every $\mu \in \mathbb{C}$ with $\mathrm{Re}\,\mu > 0$. (For the companion question, classical
perturbation theory of Lumer–Phillips, Gustafson, and Kato ensures maximal dissipativity whenever
$P$ is $A$-bounded or $A$ is $P$-bounded on $D$ with relative bound strictly less than $1$; this is
also formalized in the linked repository.)

*Reference:*
- [MathOverflow 273725](https://mathoverflow.net/questions/273725), asked on July 5, 2017 (edited
  February 3, 2020) by [André Henriques](https://mathoverflow.net/users/5690/andr%c3%a9-henriques).
-/

@[expose] public section

namespace Mathoverflow273725

universe u

set_option linter.style.formal_proof_palomar false in
/--
On a complex Hilbert space `H`, the strong sum `T = (A - P).closure` of a skew-adjoint operator `A`
(`A.adjoint = -A`) and a positive self-adjoint operator `P` (`P.adjoint = P`, `0 ≤ Re ⟪x, P x⟫_ℂ`)
sharing `D = A.domain ⊓ P.domain` as a common dense core need not be maximally dissipative
(answering [MathOverflow 273725](https://mathoverflow.net/questions/273725) in the negative).
-/
@[category research solved, AMS 47, question, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-273725/blob/429eafa556fb8db3924fabc80da3d0075b00c42d/Mathoverflow273725.lean#L2124"]
theorem mathoverflow_273725 :
    ¬ (∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (A P : H →ₗ.[ℂ] H),
        Dense (A.domain : Set H) → Dense (P.domain : Set H) →
        A.adjoint = -A → P.adjoint = P →
        (∀ x : P.domain, 0 ≤ RCLike.re (inner ℂ (x : H) (P x))) →
        Dense ((A.domain ⊓ P.domain : Submodule ℂ H) : Set H) →
        (A.domRestrict (A.domain ⊓ P.domain)).closure = A →
        (P.domRestrict (A.domain ⊓ P.domain)).closure = P →
        (∀ x : (A - P).closure.domain, RCLike.re (inner ℂ (x : H) ((A - P).closure x)) ≤ 0) ∧
          ∀ y : H, ∃ x : (A - P).closure.domain, (x : H) - (A - P).closure x = y) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Strengthened counterexample to [MathOverflow 273725](https://mathoverflow.net/questions/273725): in
every universe `u`, there exist a complex Hilbert space `H`, a densely defined genuinely unbounded
skew-adjoint operator `A`, and a densely defined genuinely unbounded positive self-adjoint operator
`P` sharing `D = A.domain ⊓ P.domain` as a common dense core such that `A - P` is closable and
`T = (A - P).closure` is dissipative, yet the orthogonal complement of `range (I - T)` is a
one-dimensional complex line `ℂ · v` (with `‖v‖ ^ 2 = 8 / 3`) and `μ • I - T` fails to be
surjective for every `μ : ℂ` with `0 < μ.re`.
-/
@[category research solved, AMS 47, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-273725/blob/429eafa556fb8db3924fabc80da3d0075b00c42d/Mathoverflow273725.lean#L1985"]
theorem exists_unbounded_strong_sum_not_max_dissipative :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H),
      by
        letI : NormedAddCommGroup H := ‹_›
        letI : InnerProductSpace ℂ H := ‹_›
        exact ∃ (_ : CompleteSpace H) (A P : H →ₗ.[ℂ] H),
          Dense (A.domain : Set H) ∧
          Dense (P.domain : Set H) ∧
          A.adjoint = -A ∧
          P.adjoint = P ∧
          (∀ x : P.domain, 0 ≤ RCLike.re (inner ℂ (x : H) (P x))) ∧
          (¬ ∃ C : ℝ, ∀ x : A.domain, ‖A x‖ ≤ C * ‖(x : H)‖) ∧
          (¬ ∃ C : ℝ, ∀ x : P.domain, ‖P x‖ ≤ C * ‖(x : H)‖) ∧
          Dense ((A.domain ⊓ P.domain : Submodule ℂ H) : Set H) ∧
          (A.domRestrict (A.domain ⊓ P.domain)).closure = A ∧
          (P.domRestrict (A.domain ⊓ P.domain)).closure = P ∧
          (A - P).IsClosable ∧
          (∀ x : (A - P).closure.domain, RCLike.re (inner ℂ (x : H) ((A - P).closure x)) ≤ 0) ∧
          (∃ v : H, v ≠ 0 ∧ ‖v‖ ^ 2 = (8 : ℝ) / 3 ∧
            ∀ w : H,
              (∀ x : (A - P).closure.domain, inner ℂ w ((x : H) - (A - P).closure x) = 0) ↔
                ∃ c : ℂ, w = c • v) ∧
          (∀ μ : ℂ, 0 < μ.re →
            ¬ ∀ y : H, ∃ x : (A - P).closure.domain, μ • (x : H) - (A - P).closure x = y) := by
  sorry

end Mathoverflow273725
