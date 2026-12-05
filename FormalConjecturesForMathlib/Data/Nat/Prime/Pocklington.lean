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

public import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Pocklington primality criterion

A lightweight single-prime Pocklington criterion in `ZMod n`, useful for certifying primality of
large concrete natural numbers with `reduce_mod_char`.
-/

namespace Nat

/-- Pocklington's primality test (single prime factor form): if `1 < n`, `r` is prime with
`n < r ^ 2`, and `c : ZMod n` satisfies `c ^ r = 1` with `c - 1` a unit in `ZMod n`
(witnessed by `inv * (c - 1) = 1`), then `n` is prime. -/
public theorem prime_of_pocklington {n r : ℕ} {c inv : ZMod n} (hn : 1 < n) (hr : r.Prime)
    (hlt : n < r ^ 2) (h1 : c ^ r = 1) (h2 : inv * (c - 1) = 1) : n.Prime := by
  by_contra hnp
  have hd := minFac_prime hn.ne'
  have : Fact n.minFac.Prime := ⟨hd⟩
  let f := ZMod.castHom (minFac_dvd n) (ZMod n.minFac)
  have hbr : f c ^ r = 1 := by rw [← map_pow, h1, map_one]
  have hb1 : f c ≠ 1 := fun hb ↦ by simpa [hb] using congrArg f h2
  have hb0 : f c ≠ 0 := fun hb ↦ by simp [hb, hr.ne_zero] at hbr
  have hord : orderOf (f c) = r :=
    (hr.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hbr)).resolve_left
      (mt orderOf_eq_one_iff.mp hb1)
  have hdvd : r ∣ n.minFac - 1 :=
    hord ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hb0)
  have h1 := hd.one_lt
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt h1) hdvd
  have hsq := minFac_sq_le_self (by omega) hnp
  have := Nat.pow_lt_pow_left (show r < n.minFac by omega) two_ne_zero
  omega

end Nat
