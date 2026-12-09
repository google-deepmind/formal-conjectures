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
# Galois groups prime to `p` and large fields

A field `K` is *large* (in the sense of Pop) if every smooth algebraic curve over `K` with a
`K`-rational point has infinitely many `K`-rational points. Jarden proved that `K` is large when
its absolute Galois group is a pro-`p` group, that is, when every finite Galois extension of `K`
has degree a power of `p`. Johnson conjectures the complementary statement: if `p` is prime to the
absolute Galois group of `K`, that is, `p` divides the degree of no finite Galois extension of
`K`, then `K` is large. The conjecture would imply the expected classification of stable fields of
positive characteristic.

To state it, a smooth curve is replaced by an affine curve given by a standard smooth `K`-algebra
of relative dimension one. Every smooth curve with a `K`-point has such an affine open
neighbourhood of that point, so this is equivalent to the definition above.

*Reference:* [arxiv/2610.41843](https://arxiv.org/abs/2610.41843)
**A conjecture on Galois groups and large fields**
by *Will Johnson*
-/

@[expose] public section

universe u

namespace Arxiv.«2610.41843»

/--
**Johnson's conjecture.** Let `p` be a prime and let `K` be a field such that `p` divides the degree
of no finite Galois extension of `K`. Then `K` is large: every affine smooth curve over `K` with a
`K`-rational point has infinitely many `K`-rational points.
-/
@[category research open, AMS 11 12 14]
theorem galois_prime_to_p_large (p : ℕ) (hp : p.Prime) (K : Type u) [Field K]
    (hK : ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L],
      ¬ p ∣ Module.finrank K L)
    (A : Type u) [CommRing A] [Algebra K A] [Algebra.IsStandardSmoothOfRelativeDimension 1 K A]
    (hA : Nonempty (A →ₐ[K] K)) :
    Infinite (A →ₐ[K] K) := by
  sorry

end Arxiv.«2610.41843»
