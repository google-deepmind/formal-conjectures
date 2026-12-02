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
# Mathoverflow 503569

Does the automorphism group $\mathrm{Aut}(K / k)$ of a transcendental field extension $K / k$
with both $k$ and $K$ algebraically closed have any proper subgroup of finite index (in particular
when $\mathrm{char}(k) > 0$)?

The question body suggests the broader reading over arbitrary transcendental extensions $K / k$ of
algebraically closed fields, which is answered here in the affirmative: for every prime $p$, every
algebraically closed field $k$ of characteristic $p$ (in particular $k = \overline{\mathbb{F}_p}$),
and $K = \overline{k(t)}$, the relative inseparable-degree index yields a surjective homomorphism
$\mathrm{Aut}(K / k) \twoheadrightarrow \mathbb{Z}$ and hence proper normal subgroups of every
finite index $n \ge 2$. In a
[follow-up comment](https://mathoverflow.net/questions/503569#comment1312258_503569), the asker
clarified that the intended case is $k = \overline{\mathbb{F}_p}$ with $K / k$ of infinite
transcendence degree; that intended case is left open by the linked proof.

*Reference:* [mathoverflow/503569](https://mathoverflow.net/questions/503569) asked by user
[*bm3253*](https://mathoverflow.net/users/550298/bm3253)
-/

@[expose] public section

universe u v

namespace Mathoverflow503569

set_option linter.style.formal_proof_palomar false in
/--
Under the broader reading of [mathoverflow/503569](https://mathoverflow.net/questions/503569)
ranging over all transcendental extensions $K / k$ of algebraically closed fields, is it true that
$\mathrm{Aut}(K / k)$ never has a proper subgroup of finite index?

The answer to this broader reading is no: when $k$ is algebraically closed of prime characteristic
$p$ and $K = \overline{k(t)}$ (transcendence degree $1$), there is a surjective group homomorphism
$\mathrm{Aut}(K / k) \twoheadrightarrow \mathbb{Z}$, giving proper normal subgroups of every
finite index $n \ge 2$. The asker's intended case in which $k = \overline{\mathbb{F}_p}$ and
$K / k$ has infinite transcendence degree remains open.
-/
@[category research solved, question, AMS 12 20, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-503569/blob/1c59bb67814937d2e2272f0688f6aa18efa6db8a/Mathoverflow503569.lean#L948"]
theorem mathoverflow_503569 :
    ¬ ∀ (k : Type u) (K : Type v) [Field k] [Field K] [Algebra k K]
        [IsAlgClosed k] [IsAlgClosed K], ¬ Algebra.IsAlgebraic k K →
        ∀ H : Subgroup (K ≃ₐ[k] K), H.FiniteIndex → H = ⊤ := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Strengthened positive-characteristic form of `mathoverflow_503569`: for every prime $p$, every
field $k$ of characteristic $p$, and $K = \overline{k(t)}$, the automorphism group
$\mathrm{Aut}(K / k)$ admits a surjective group homomorphism onto $\mathbb{Z}$, and therefore
possesses normal subgroups of every finite index $n \ge 1$.
-/
@[category research solved, AMS 12 20, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-503569/blob/1c59bb67814937d2e2272f0688f6aa18efa6db8a/Mathoverflow503569.lean#L853"]
theorem mathoverflow_503569.variants.surjective_hom_to_int (p : ℕ) [Fact p.Prime] (k : Type u)
    [Field k] [CharP k p] :
    ∃ ν : (AlgebraicClosure (RatFunc k) ≃ₐ[k] AlgebraicClosure (RatFunc k)) →* Multiplicative ℤ,
      Function.Surjective ν := by
  sorry

end Mathoverflow503569
