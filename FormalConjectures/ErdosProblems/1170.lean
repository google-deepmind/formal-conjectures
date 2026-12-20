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
# Erdős Problem 1170

*References:*
- [erdosproblems.com/1170](https://www.erdosproblems.com/1170)
- [Va99] Various, *Some of Paul's favorite problems*. Booklet produced for the conference
  "Paul Erdős and his mathematics", Budapest, July 1999 (1999), 7.86.
- [La82] Laver, R. *Saturated ideals and nonregular ultrafilters.* Patras Logic Symposion
  (Patras, 1980), pp. 297–305 (1982).
- [FoHa03] Foreman, M.; Hajnal, A. *A partition relation for successors of large cardinals.*
  Math. Ann. 325 (2003), 583–623.
-/

@[expose] public section

open Cardinal Ordinal
open scoped Cardinal

namespace Erdos1170

/--
**Erdős Problem 1170** [Va99, 7.86]. Is it consistent with ZFC that
$\omega_2 \to (\alpha)^2_2$ for every $\alpha < \omega_2$?

Consistency results about models of ZFC are not directly formalizable inside Lean's fixed
model, so only the underlying partition relation is recorded here.

Two off-diagonal partial results are known. Laver [La82] proved the consistency of
$\omega_2 \to (\omega_1 \cdot 2 + 1, \alpha)^2$ for every $\alpha < \omega_2$, and
Foreman and Hajnal [FoHa03] proved the consistency of
$\omega_2 \to (\omega_1^2 + 1, \alpha)^2$ for every $\alpha < \omega_2$.
-/
@[category research open, question, AMS 3]
theorem erdos_1170 :
    ∀ α : Ordinal.{0}, α < ω_ 2 → OrdinalRamsey (ω_ 2) α α := by
  sorry

end Erdos1170
