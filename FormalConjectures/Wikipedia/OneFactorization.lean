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
# The 1-factorization and perfect 1-factorization conjectures

A 1-factorization of a graph is a partition of its edges into perfect matchings. A $k$-regular
graph has a 1-factorization exactly when its edges can be properly coloured with $k$ colours.

The 1-factorization conjecture says that a $k$-regular graph on $2n$ vertices has a
1-factorization if $k \ge n$ for odd $n$, or $k \ge n - 1$ for even $n$ [CH85]. It holds for all
sufficiently large $n$ [CKLOT16].

A 1-factorization is perfect if the union of any two of its perfect matchings is a Hamiltonian
cycle. Kotzig conjectured that every complete graph $K_{2n}$ with $n \ge 2$ has a perfect
1-factorization [Wa97]. It is known when $2n = p + 1$ or $2n = 2p$ for an odd prime $p$, and for
some other orders. The smallest open case is $K_{64}$.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Graph_factorization)
- [CH85] Chetwynd, A. G. and Hilton, A. J. W., *Regular graphs of high degree are
  1-factorizable*. Proc. London Math. Soc. 50 (1985), 193-206.
- [CKLOT16] Csaba, B., Kühn, D., Lo, A., Osthus, D. and Treglown, A., *Proof of the
  1-factorization and Hamilton decomposition conjectures*. Mem. Amer. Math. Soc. 244 (2016).
- [Wa97] Wallis, W. D., *One-factorizations*, Chapter 16: Perfect factorizations. Springer (1997).
-/

@[expose] public section

open SimpleGraph

namespace OneFactorization

/--
The 1-factorization conjecture: let $G$ be a $k$-regular graph on $2n$ vertices. If $n$ is odd
and $k \ge n$, or $n$ is even and $k \ge n - 1$, then $G$ has a 1-factorization, that is, its
edges can be properly coloured with $k$ colours.
-/
@[category research open, AMS 5]
theorem one_factorization_conjecture (n k : ℕ) (G : SimpleGraph (Fin (2 * n)))
    [DecidableRel G.Adj] (hG : G.IsRegularOfDegree k)
    (hk : (Odd n ∧ n ≤ k) ∨ (Even n ∧ n - 1 ≤ k)) : G.lineGraph.Colorable k := by
  sorry

/--
Chetwynd and Hilton proved the 1-factorization conjecture when $k \ge 12n/7$ [CH85].
-/
@[category research solved, AMS 5]
theorem one_factorization_conjecture.variants.chetwynd_hilton (n k : ℕ)
    (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj] (hG : G.IsRegularOfDegree k)
    (hk : 12 * n ≤ 7 * k) : G.lineGraph.Colorable k := by
  sorry

/--
The 1-factorization conjecture holds for all sufficiently large $n$ [CKLOT16].
-/
@[category research solved, AMS 5]
theorem one_factorization_conjecture.variants.large_n :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (k : ℕ) (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj],
      G.IsRegularOfDegree k → ((Odd n ∧ n ≤ k) ∨ (Even n ∧ n - 1 ≤ k)) →
        G.lineGraph.Colorable k := by
  sorry

/-- A 1-factorization of the complete graph $K_m$: a colouring of its edges with $m - 1$ colours
such that edges with a common end have different colours. Each colour class is then a perfect
matching. -/
def IsOneFactorization {m : ℕ} (c : Sym2 (Fin m) → Fin (m - 1)) : Prop :=
  ∀ u v w, u ≠ v → u ≠ w → v ≠ w → c s(u, v) ≠ c s(u, w)

/-- A perfect 1-factorization of $K_m$: a 1-factorization in which the union of any two colour
classes is connected. The union of two perfect matchings is a disjoint union of even cycles, so
it is connected exactly when it is a Hamiltonian cycle. -/
def IsPerfectOneFactorization {m : ℕ} (c : Sym2 (Fin m) → Fin (m - 1)) : Prop :=
  IsOneFactorization c ∧
    ∀ i j, i ≠ j → (SimpleGraph.fromRel fun u v ↦ c s(u, v) = i ∨ c s(u, v) = j).Connected

/-- Sanity check: colouring the edge $uv$ of $K_4$ by the bitwise XOR of $u$ and $v$ gives a
1-factorization. -/
@[category test, AMS 5]
theorem isOneFactorization_four :
    IsOneFactorization (m := 4) (Sym2.lift ⟨fun u v ↦ ⟨((u.val ^^^ v.val) + 2) % 3, by omega⟩,
      fun u v ↦ Fin.ext (by simp only [Nat.xor_comm])⟩) := by
  unfold IsOneFactorization
  decide

/--
Kotzig's perfect 1-factorization conjecture: for every $n \ge 2$, the complete graph $K_{2n}$ has
a perfect 1-factorization.
-/
@[category research open, AMS 5]
theorem perfect_one_factorization_conjecture (n : ℕ) (hn : 2 ≤ n) :
    ∃ c : Sym2 (Fin (2 * n)) → Fin (2 * n - 1), IsPerfectOneFactorization c := by
  sorry

/--
$K_{p+1}$ has a perfect 1-factorization for every odd prime $p$ [Wa97].
-/
@[category research solved, AMS 5]
theorem perfect_one_factorization_conjecture.variants.prime_add_one (p : ℕ) (hp : p.Prime)
    (hodd : Odd p) : ∃ c : Sym2 (Fin (p + 1)) → Fin (p + 1 - 1), IsPerfectOneFactorization c := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast CharP.cast_ne_zero_of_ne_of_prime (ZMod p) Nat.prime_two
      (hodd.ne_two_of_dvd_nat (dvd_refl p))
  let k := (ZMod.finEquiv p).toEquiv.symm
  let e := (Equiv.optionCongr k).trans (finSuccEquiv p).symm
  let f (x y : Option (ZMod p)) := x.getD (y.getD 0) + y.getD (x.getD 0)
  let c := Sym2.lift ⟨fun u v ↦ k (f (e.symm u) (e.symm v)),
    fun _ _ ↦ congrArg k (add_comm _ _)⟩
  refine ⟨c, ?_, ?_⟩
  · unfold IsOneFactorization
    rw [e.surjective.forall₃]
    intro u v w
    have hd (x y : ZMod p) : x + x = y + y ↔ x = y := by
      rw [← two_mul, ← two_mul, mul_right_inj' h2]
    cases u <;> cases v <;> cases w <;> simp [c, f, hd]
    grind
  intro i j
  obtain ⟨i, rfl⟩ := k.surjective i
  obtain ⟨j, rfl⟩ := k.surjective j
  intro hij
  let G := SimpleGraph.fromRel fun u v ↦ c s(u, v) = k i ∨ c s(u, v) = k j
  have edge (x y) (h : f x y = i ∨ f x y = j) : G.Reachable (e x) (e y) := by
    by_cases he : e x = e y
    · rw [he]
    exact Adj.reachable ⟨he, Or.inl (by simpa [c] using h)⟩
  let a := i / 2
  refine (connected_iff_exists_forall_reachable G).mpr ⟨e (some a), ?_⟩
  rw [e.surjective.forall]
  rintro (_ | x)
  · apply edge
    left
    simp [f, a, ← two_mul, mul_div_cancel₀ _ h2]
  have hstep (n : ℕ) : G.Reachable (e (some a)) (e (some (a + n * (j - i)))) := by
    induction n with
    | zero => simp
    | succ n ih =>
      refine ih.trans ((edge _ (some (i - (a + n * (j - i)))) (Or.inl ?_)).trans
        (edge _ _ (Or.inr ?_))) <;> simp [f]
      ring
  have hne : j - i ≠ 0 := sub_ne_zero.mpr fun h ↦ hij (congrArg k h.symm)
  simpa [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hne] using hstep ((x - a) / (j - i)).val

/--
$K_{2p}$ has a perfect 1-factorization for every odd prime $p$ (Anderson; Nakamura) [Wa97].
-/
@[category research solved, AMS 5]
theorem perfect_one_factorization_conjecture.variants.two_mul_prime (p : ℕ) (hp : p.Prime)
    (hodd : Odd p) : ∃ c : Sym2 (Fin (2 * p)) → Fin (2 * p - 1), IsPerfectOneFactorization c := by
  -- Vertices `ZMod p × Bool`. An edge inside a layer, or a vertical edge `(x, a)(x, b)`, has colour
  -- `inl (x + y)`; any other edge between the layers has colour `inr (y - x)`, where `x` is the
  -- coordinate of its end in the layer `false`.
  have : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast CharP.cast_ne_zero_of_ne_of_prime (ZMod p) Nat.prime_two
      (hodd.ne_two_of_dvd_nat (dvd_refl p))
  have hp1 := hp.one_lt
  let f (u v : ZMod p × Bool) : ZMod p ⊕ {d : ZMod p // d ≠ 0} :=
    if h : u.2 = v.2 ∨ u.1 = v.1 then .inl (u.1 + v.1)
    else if u.2 then .inr ⟨u.1 - v.1, sub_ne_zero.2 fun e ↦ h (.inr e)⟩
    else .inr ⟨v.1 - u.1, sub_ne_zero.2 fun e ↦ h (.inr e.symm)⟩
  have hs (u v) : f u v = f v u := by
    obtain ⟨x, _ | _⟩ := u <;> obtain ⟨y, _ | _⟩ := v <;> simp [f, add_comm, @eq_comm _ y x]
  let e : ZMod p × Bool ≃ Fin (2 * p) := Fintype.equivFinOfCardEq (by simp [ZMod.card, mul_comm])
  let k : ZMod p ⊕ {d : ZMod p // d ≠ 0} ≃ Fin (2 * p - 1) := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_subtype_compl, Fintype.card_subtype_eq, ZMod.card]; omega)
  let c := Sym2.lift ⟨fun u v ↦ k (f (e.symm u) (e.symm v)), fun _ _ ↦ congrArg k (hs _ _)⟩
  refine ⟨c, ?_, ?_⟩
  · unfold IsOneFactorization
    rw [e.surjective.forall₃]
    rintro ⟨x, _ | _⟩ ⟨y, _ | _⟩ ⟨z, _ | _⟩ h h' h'' <;> by_cases hy : x = y <;>
      by_cases hz : x = z <;> simp_all [c, f] <;> exact fun e ↦ h e.symm
  intro i j
  obtain ⟨i, rfl⟩ := k.surjective i
  obtain ⟨j, rfl⟩ := k.surjective j
  intro hij
  replace hij : i ≠ j := fun h ↦ hij (congrArg k h)
  let G := SimpleGraph.fromRel fun u v ↦ c s(u, v) = k i ∨ c s(u, v) = k j
  -- It suffices that a set closed under the edges of colours `i` and `j` is everything.
  suffices H : ∀ S : ZMod p × Bool → Prop,
      (∀ u v, u ≠ v → (f u v = i ∨ f u v = j) → S u → S v) → ∀ u v, S u → S v by
    refine (connected_iff _).2 ⟨fun u v ↦ ?_, ⟨e (0, false)⟩⟩
    simpa using H (fun x ↦ G.Reachable u (e x)) (fun x y hxy hc hx ↦ hx.trans (Adj.reachable
      ⟨e.injective.ne hxy, Or.inl (by rcases hc with h | h <;> simp [c, h])⟩)) (e.symm u) (e.symm v)
      (by simp)
  intro S hS
  -- a set of `ZMod p` closed under a nonzero translation is everything or empty
  have shift {d : ZMod p} (hd : d ≠ 0) (T : ZMod p → Prop) (h : ∀ x, T x → T (x + d)) (x y)
      (hx : T x) : T y := by
    have h' (n : ℕ) : T (x + n * d) := by
      induction n with
      | zero => simpa using hx
      | succ n ih => convert h _ ih using 1; push_cast; ring
    simpa [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hd] using h' ((y - x) / d).val
  have refl (c) (hc : .inl c = i ∨ .inl c = j) (x a) (hx : S (x, a)) : S (c - x, a) := by
    by_cases hxc : x = c - x
    · rwa [← hxc]
    · exact hS _ _ (by simpa using hxc) (by simpa [f] using hc) hx
  have up (d) (hd : .inr d = i ∨ .inr d = j) (x) (hx : S (x, false)) : S (x + d.1, true) :=
    hS _ _ (by simp) (by simpa [f, d.2] using hd) hx
  have down (d) (hd : .inr d = i ∨ .inr d = j) (x) (hx : S (x, true)) : S (x - d.1, false) := by
    refine hS _ _ (by simp) ?_ hx
    have : x ≠ x - d.1 := fun h ↦ d.2 (by linear_combination h)
    simpa [f, this] using hd
  -- one colour of type `inr` and a connected bottom layer suffice
  have fin (d) (hd : .inr d = i ∨ .inr d = j) (hb : ∀ x y, S (x, false) → S (y, false)) :
      ∀ u v, S u → S v := by
    have h0 (u) (h : S u) : S (0, false) := by
      obtain ⟨x, _ | _⟩ := u
      exacts [hb _ _ h, hb _ _ (down d hd _ h)]
    rintro u ⟨y, _ | _⟩ h
    · exact hb _ _ (h0 u h)
    · simpa using up d hd _ (hb _ (y - d.1) (h0 u h))
  have mixed (c d) (hc : .inl c = i ∨ .inl c = j) (hd : .inr d = i ∨ .inr d = j) :
      ∀ u v, S u → S v :=
    fin d hd (shift (mul_ne_zero h2 d.2) _ fun x hx ↦ by
      convert refl c hc _ _ (down d hd _ (refl c hc _ _ (up d hd x hx))) using 2; ring)
  rcases i with i | i <;> rcases j with j | j
  · have hsh (a) : ∀ x y, S (x, a) → S (y, a) := shift (d := j - i) (sub_ne_zero.2 fun h ↦ hij (by rw [h]))
      (fun x ↦ S (x, a)) fun x hx ↦ by
        convert refl j (.inr rfl) _ _ (refl i (.inl rfl) x a hx) using 2; ring
    rintro ⟨x, a⟩ ⟨y, b⟩ h
    refine hsh b (i / 2) y ?_
    have hc : i / 2 + i / 2 = i := by rw [← two_mul, mul_div_cancel₀ _ h2]
    by_cases hab : a = b
    · exact hab ▸ hsh a x (i / 2) h
    · exact hS _ _ (by simpa using hab) (by simp [f, hc]) (hsh a x (i / 2) h)
  · exact mixed i j (.inl rfl) (.inr rfl)
  · exact mixed j i (.inr rfl) (.inl rfl)
  · exact fin i (.inl rfl) (shift (d := i.1 - j.1) (sub_ne_zero.2 fun h ↦ hij (by rw [Subtype.ext h])) _
      fun x hx ↦ by convert down j (.inr rfl) _ (up i (.inl rfl) x hx) using 2; ring)

end OneFactorization
