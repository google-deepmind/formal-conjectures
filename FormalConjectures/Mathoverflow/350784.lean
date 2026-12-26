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
# Mathoverflow 350784: Number of residues of a self-power sum modulo primes

For a prime $p$, let $w_p$ be the number of distinct residues modulo $p$ of
$k^{k+1}+(k+1)^k$ as $k$ runs through $0,\ldots,p-1$.
Zhi-Wei Sun asked whether $w_p=(1-e^{-1})p+O(\sqrt p)$ as $p$ tends to infinity through the
primes.

*References:*
- [mathoverflow/350784](https://mathoverflow.net/questions/350784).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
-/

@[expose] public section

namespace Mathoverflow350784

open Filter Asymptotics

/-- The number of distinct residues of $k^{k+1}+(k+1)^k$ modulo $p$, for $0\le k<p$. -/
def w (p : ℕ) : ℕ :=
  ((Finset.range p).image (fun k : ℕ => ((k ^ (k + 1) + (k + 1) ^ k : ℕ) : ZMod p))).card

/-- Does $w_p=(1-e^{-1})p+O(\sqrt p)$ hold as $p$ tends to infinity through the primes? -/
@[category research open, question, AMS 11]
theorem mathoverflow_350784 :
    (fun p : ℕ => (w p : ℝ) - (1 - Real.exp (-1)) * (p : ℝ)) =O[
      atTop ⊓ 𝓟 {p : ℕ | p.Prime}] (fun p : ℕ => Real.sqrt (p : ℝ)) := by
  sorry

end Mathoverflow350784
