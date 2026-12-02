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
# Mathoverflow 501336

Let $f, g : \mathbb{C}^n \to \mathbb{C}^n$ be maps such that $g$ is holomorphic and surjective and
$f \circ g$ is holomorphic (with no a priori continuity or boundedness assumed on $f$, and no
openness, properness, or finiteness assumed on $g$). Is $f$ necessarily holomorphic?

In a subsequent edit to the MathOverflow post, the author further assumed that $f$ is a continuous
bijection and that $g$ is a quasi-finite polynomial map that is bijective on a Zariski-open subset.
The theorem formalized here resolves the original unrestricted question in the affirmative in every
dimension $n \ge 0$, and in particular implies the edited version; it extends to any holomorphic map
$g$ from a connected open set $U \subseteq \mathbb{C}^n$ onto an open set $V \subseteq \mathbb{C}^n$
and any map $f : \mathbb{C}^n \to E$ into a complex Banach space $E$ with $f \circ g$ holomorphic
on $U$.

*Reference:* [mathoverflow/501336](https://mathoverflow.net/questions/501336) asked by
[*AlexVIM*](https://mathoverflow.net/users/560431/alexvim)
-/

@[expose] public section

namespace Mathoverflow501336

set_option linter.style.formal_proof_palomar false in
/--
For every $n \in \mathbb{N}$ and all maps $f, g : \mathbb{C}^n \to \mathbb{C}^n$, if $g$ is
holomorphic and surjective and $f \circ g$ is holomorphic, then $f$ is holomorphic.
-/
@[category research solved, question, AMS 32, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-501336/blob/05095e1c4a6cc1b860350b7d4bf360dc652d9c75/Mathoverflow501336.lean#L3639"]
theorem mathoverflow_501336 (n : ℕ) (f g : (Fin n → ℂ) → (Fin n → ℂ))
    (hg : Differentiable ℂ g) (hsurj : Function.Surjective g) (hfg : Differentiable ℂ (f ∘ g)) :
    Differentiable ℂ f := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Local connected-domain and Banach-valued generalization of
[mathoverflow/501336](https://mathoverflow.net/questions/501336): if $U, V \subseteq \mathbb{C}^n$
are open with $U$ preconnected, $g : \mathbb{C}^n \to \mathbb{C}^n$ is holomorphic on $U$ with
$g(U) = V$, and $f : \mathbb{C}^n \to E$ (into a complete complex normed space $E$) satisfies that
$f \circ g$ is holomorphic on $U$, then $f$ is holomorphic on $V$.
-/
@[category research solved, AMS 32, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-501336/blob/05095e1c4a6cc1b860350b7d4bf360dc652d9c75/Mathoverflow501336.lean#L2956"]
theorem mathoverflow_501336.variants.local_banach {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {U V : Set (Fin n → ℂ)} (hU : IsOpen U) (hUconn : IsPreconnected U) (hV : IsOpen V)
    {f : (Fin n → ℂ) → E} {g : (Fin n → ℂ) → (Fin n → ℂ)}
    (hg : DifferentiableOn ℂ g U) (hsurj : g '' U = V)
    (hfg : DifferentiableOn ℂ (f ∘ g) U) :
    DifferentiableOn ℂ f V := by
  sorry

end Mathoverflow501336
