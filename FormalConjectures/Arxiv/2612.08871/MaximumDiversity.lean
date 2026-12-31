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
# Maximum diversity of intersecting families

The *diversity* of a family $\mathcal{F}$ is
$\gamma(\mathcal{F}) = |\mathcal{F}| - \Delta(\mathcal{F})$, where $\Delta(\mathcal{F})$ is the
largest number of members of $\mathcal{F}$ that contain a common point. Frankl and Wang conjectured
that every intersecting family $\mathcal{F}$ of $k$-subsets of $[n]$ with $n > 4 k$ satisfies
$\gamma(\mathcal{F}) \le C(n - 3, k - 2)$. Frankl and Wang proved this for $n > 10 k$, and the paper
below proves it for $n \ge 4 k$ when $n \ge 6000$, leaving the range
$4 k < n < 6000$ with $n \le 10 k$ open. The full $n > 4 k$ conjecture has since been proved
(see `PALOMAR-2026-12-24-000012`).

*Reference:* [arxiv/2612.08871](https://arxiv.org/abs/2612.08871)
**Maximum diversity of intersecting families**
-/

@[expose] public section

namespace Arxiv.«2612.08871»

/-- The diversity $\gamma(\mathcal{F}) = |\mathcal{F}| - \Delta(\mathcal{F})$ of a family
$\mathcal{F}$ of subsets of $[n]$, where $\Delta(\mathcal{F})$ is the largest number of members of
$\mathcal{F}$ that contain a common point. -/
def diversity {n : ℕ} (ℱ : Finset (Finset (Fin n))) : ℕ :=
  ℱ.card - Finset.univ.sup fun x => (ℱ.filter (x ∈ ·)).card

/--
The conjecture of Frankl and Wang: if $n > 4 k$ and $\mathcal{F}$ is an intersecting family of
$k$-subsets of $[n]$, then $\gamma(\mathcal{F}) \le C(n - 3, k - 2)$.

Proved unconditionally in a Lean 4 formalization registered as `PALOMAR-2026-12-24-000012`.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000012&version=1"]
theorem diversity_le_choose (n k : ℕ) (hk : 2 ≤ k) (hn : 4 * k < n)
    (ℱ : Finset (Finset (Fin n))) (hℱ : (ℱ : Set (Finset (Fin n))).Intersecting)
    (hsize : ∀ F ∈ ℱ, F.card = k) :
    diversity ℱ ≤ (n - 3).choose (k - 2) := by
  sorry

end Arxiv.«2612.08871»
