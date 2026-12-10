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
# Composite values of shifted exponentials

*Reference:* [arXiv:2010.01789](https://arxiv.org/abs/2010.01789)
**Composite values of shifted exponentials**
by *Olli Järviniemi, Joni Teräväinen*
-/

@[expose] public section

namespace Arxiv.«2010.01789»

/-- **Hooley's problem.** The number `2 ^ n + 5` is composite for almost all `n`: the set of
`n` for which `2 ^ n + 5` is prime has natural density `0`. This was proposed by Kalai as a
possible Polymath project and is open. Järviniemi and Teräväinen prove it assuming the
generalized Riemann hypothesis and a form of the pair correlation conjecture. -/
@[category research open, AMS 11]
theorem two_pow_add_five_composite_almost_all :
    {n : ℕ | (2 ^ n + 5).Prime}.HasDensity 0 := by
  sorry

end Arxiv.«2010.01789»
