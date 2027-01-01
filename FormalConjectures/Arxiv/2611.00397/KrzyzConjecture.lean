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
# Krzyż's conjecture

If $f$ is holomorphic on the unit disc, bounded in modulus by one, and has no zeros, then Krzyż's
conjecture says that every Taylor coefficient of positive order has modulus at most $2 / e$. The
bound is attained by $\exp(-(1 - z^n) / (1 + z^n))$. The conjecture is known for the first few
coefficients, and the cited paper treats the seventh.

*Reference:* [arxiv/2611.00397](https://arxiv.org/abs/2611.00397)
**Krzyż's conjecture for the seventh coefficient**
by *Xiaohui Xie*
-/

@[expose] public section

namespace Arxiv.«2611.00397»

/-- **Krzyż's conjecture.** A zero-free holomorphic function on the unit disc bounded by one has
all Taylor coefficients of positive order bounded in modulus by $2 / e$.

The answer is yes. Lean proofs by Ian Chan and by Mira (December 2026) are registered as
[PALOMAR-2026-12-15-000019](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000019) and
[PALOMAR-2026-12-15-000052](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000052).
-/
@[category research solved, AMS 30,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000019",
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000052"]
theorem krzyz_conjecture {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hbound : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1)
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    ‖iteratedDeriv n f 0‖ / n.factorial ≤ 2 / Real.exp 1 := by
  sorry

end Arxiv.«2611.00397»
