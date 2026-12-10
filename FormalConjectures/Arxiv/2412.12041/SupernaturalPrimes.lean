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
# The set of prime numbers is supernatural

*Reference:* [arXiv:2412.12041](https://arxiv.org/abs/2412.12041)
**Conjecture: the set of prime numbers is supernatural** by *Arnaud Mayeux*

Let $\mathbb{I}$ be the set of positive integers. A function
$f : \mathbb{I} \to \mathbb{I}$ is a *natural function* if it is built from the identity
function and the constant functions by finitely many pointwise applications of addition,
multiplication, and exponentiation.

Mayeux's Conjecture 2.1 (stated in §2.1) says that a non-constant natural function cannot
take only prime values:
$$f(\mathbb{I}) \not\subset \mathbb{P}.$$
Equivalently, every natural function whose values are all prime is constant.

In the paper's terminology, an infinite set is *natural* if it is the image of a non-constant
natural function, and *supernatural* if it contains no natural subset. The conjecture says
that the set of prime numbers is supernatural.

The conjecture is open.
-/

@[expose] public section

namespace Arxiv.«2412.12041»

/--
`IsNaturalFunction f` says that `f : ℕ+ → ℕ+` is a natural function in the sense of
Mayeux: it is obtained from the identity function and the constant functions by finitely
many pointwise additions, multiplications, and exponentiations.
-/
inductive IsNaturalFunction : (ℕ+ → ℕ+) → Prop
  /-- The identity function `n ↦ n` is a natural function. -/
  | id : IsNaturalFunction (fun n => n)
  /-- Every constant function `n ↦ a`, with `a` a positive integer, is a natural function. -/
  | const (a : ℕ+) : IsNaturalFunction (fun _ => a)
  /-- A pointwise sum of natural functions is a natural function. -/
  | add {f g : ℕ+ → ℕ+} (hf : IsNaturalFunction f) (hg : IsNaturalFunction g) :
      IsNaturalFunction (fun n => f n + g n)
  /-- A pointwise product of natural functions is a natural function. -/
  | mul {f g : ℕ+ → ℕ+} (hf : IsNaturalFunction f) (hg : IsNaturalFunction g) :
      IsNaturalFunction (fun n => f n * g n)
  /-- A pointwise exponential of natural functions is a natural function. -/
  | pow {f g : ℕ+ → ℕ+} (hf : IsNaturalFunction f) (hg : IsNaturalFunction g) :
      IsNaturalFunction (fun n => f n ^ (g n : ℕ))

/--
**Conjecture 2.1 (Mayeux).** For every non-constant natural function
$f : \mathbb{I} \to \mathbb{I}$, the image $f(\mathbb{I})$ is not contained in the set
$\mathbb{P}$ of prime numbers.

In other words, no non-constant natural function takes only prime values.

This conjecture is **open**.
-/
@[category research open, AMS 5 11]
theorem supernatural_primes (f : ℕ+ → ℕ+) (hf : IsNaturalFunction f)
    (hnc : ¬ ∃ c : ℕ+, f = fun _ => c) :
    ∃ n : ℕ+, ¬ (f n : ℕ).Prime := by
  sorry

end Arxiv.«2412.12041»
