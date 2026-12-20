import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Prime.Basic

namespace Batch075

theorem divisor_obstruction {n d : ℕ} (h : n.fib.Prime) (hd : d ∣ n)
    (hlt : d < n) : d ≤ 2 := by
  by_contra! hbig
  have hdvd : d.fib ∣ n.fib := by
    have hg := Nat.gcd_dvd_right d.fib n.fib
    rwa [← Nat.fib_gcd, Nat.gcd_eq_left hd] at hg
  have hl := (Nat.fib_lt_fib (show 2 ≤ d by omega)).mpr hlt
  have hb := (Nat.fib_lt_fib (show 2 ≤ 2 by decide)).mpr hbig
  have he := (h.eq_one_or_self_of_dvd _ hdvd).resolve_right (ne_of_lt hl)
  exact (ne_of_gt hb) (he.trans (by decide : 1 = Nat.fib 2))

theorem prime_index {n : ℕ} (hn : 4 < n) (h : n.fib.Prime) : n.Prime := by
  apply Nat.prime_def_lt'.mpr
  refine ⟨by omega, ?_⟩
  intro d hd hlt hdvd
  have hsmall := divisor_obstruction h hdvd hlt
  have he : d = 2 := by omega
  subst d
  obtain ⟨m, hm⟩ := hdvd
  have hmd : m ∣ n := ⟨2, hm.trans (Nat.mul_comm _ _)⟩
  have := divisor_obstruction h hmd (by omega)
  omega

#print axioms divisor_obstruction
#print axioms prime_index
end Batch075
