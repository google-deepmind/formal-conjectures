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
# Erdős Problem 1100

*References:*
- [erdosproblems.com/1100](https://www.erdosproblems.com/1100)
- [ErHa78] Erdős, P. and Hall, R. R., *On some unconventional problems on the divisors of
  integers*. J. Austral. Math. Soc. Ser. A 25 (1978), 479-485.
  [PDF](https://www.renyi.hu/~p_erdos/1978-26.pdf)
- [Er81h] Erdős, P., *Some problems and results on additive and multiplicative number theory*.
  Analytic number theory (Philadelphia, Pa., 1980) (1981), 171-182.
  [PDF](https://www.renyi.hu/~p_erdos/1981-33.pdf)
- [ErTe89] Erdős, P. and Tenenbaum, G., *Sur les fonctions arithmétiques liées aux diviseurs
  consécutifs*. J. Number Theory 31 (1989), 285-311.
  [PDF](https://www.renyi.hu/~p_erdos/1989-37.pdf)

The function $\tau_\perp(n)$ is called $\tau_r(n)$ in [Er81h] and $f(n)$ in [ErHa78] and [ErTe89].
-/

@[expose] public section

open Filter Asymptotics
open scoped ArithmeticFunction.omega

namespace Erdos1100

/-- $\tau_\perp(n)$ is the number of indices $i$ such that the divisors $d_i<d_{i+1}$ of $n$ that
are consecutive in increasing order are coprime. As in `Erdos1099`, `Nat.nth (· ∣ n) i` is the
$(i+1)$-th smallest divisor of `n` (counting from $0$), and `i` runs over the $\tau(n)-1$ pairs of
consecutive divisors. For $n = 0$ and $n = 1$ there are no such pairs and the value is $0$. -/
noncomputable def tauPerp (n : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin (n.divisors.card - 1) ↦
    Nat.Coprime (Nat.nth (· ∣ n) i) (Nat.nth (· ∣ n) ((i : ℕ) + 1))).card

/-- $g(k)$ is the maximum of $\tau_\perp(n)$ over the squarefree $n$ with $\omega(n)=k$. The set of
values is nonempty (take $n$ a product of $k$ distinct primes) and bounded by $2^k$, because
$\tau_\perp(n)<\tau(n)=2^k$, so `sSup` is a true maximum. -/
noncomputable def g (k : ℕ) : ℕ :=
  sSup {t : ℕ | ∃ n : ℕ, Squarefree n ∧ ω n = k ∧ tauPerp n = t}

/--
If $1=d_1<\cdots<d_{\tau(n)}=n$ are the divisors of $n$, then let $\tau_\perp(n)$ count the number
of $i$ for which $(d_i,d_{i+1})=1$.

Is it true that $\tau_\perp(n)/\omega(n)\to \infty$ for almost all $n$?

This is the first part, asked by Erdős and Hall [ErHa78, p. 483]. We read it as: for every $C$ the
set of $n$ with $\tau_\perp(n)\leq C\omega(n)$ has natural density $0$. This is equivalent to
$\tau_\perp(n)/\omega(n)\to\infty$ along a set of density $1$, and it avoids dividing by
$\omega(1)=0$.

The answer is yes. By [ErTe89, Corollary 2, p. 288], $\tau_\perp(n)\geq(\log n)^{\log 3-1+o(1)}$
for almost all $n$ (see `erdos_1100.variants.normal_order`), while $\omega(n)\sim\log\log n$ for
almost all $n$ (Hardy-Ramanujan).
-/
@[category research solved, question, AMS 11]
theorem erdos_1100.parts.i :
    ∀ C : ℝ, {n : ℕ | (tauPerp n : ℝ) ≤ C * (ω n : ℝ)}.HasDensity 0 := by
  sorry

/--
If $1=d_1<\cdots<d_{\tau(n)}=n$ are the divisors of $n$, then let $\tau_\perp(n)$ count the number
of $i$ for which $(d_i,d_{i+1})=1$.

Is it true that
$$\tau_\perp(n)< \exp((\log n)^{o(1)})$$
for all $n$?

This is the second part. Erdős and Hall [ErHa78, p. 483] say it would be reasonable to expect
that for every $\epsilon>0$ one has $\tau_\perp(n)<\exp((\log n)^{\epsilon})$; the problem page
asks it as a question. We read $o(1)$ as: for every $\epsilon>0$ and all sufficiently large $n$.
This is equivalent to a bound for all $n$ with an exponent that tends to $0$. A bound for all $n$
with a fixed small $\epsilon$ fails: for example $\tau_\perp(30)=4>\exp((\log 30)^{0.1})$.

The answer is no. Erdős and Tenenbaum [ErTe89, Theorem 4, p. 289] proved
$\max_{n\leq x}\tau_\perp(n)\geq\exp\bigl(((\log 2)^2+o(1))\log x/(\log\log x)^2\bigr)$ (see
`erdos_1100.variants.erdos_tenenbaum_max`). This gives infinitely many $n$ with
$\tau_\perp(n)>\exp((\log n)^{1/2})$.
-/
@[category research solved, question, AMS 11]
theorem erdos_1100.parts.ii :
    ¬ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (tauPerp n : ℝ) < Real.exp (Real.log n ^ ε) := by
  sorry

def erdos_1100.parts.iii.answer : ℕ → ℝ := sorry

/--
Let
$$g(k) = \max_{\omega(n)=k}\tau_\perp(n),$$
where $\omega(n)$ counts the number of distinct prime divisors of $n$, and $n$ is restricted to
squarefree integers. Determine the growth of $g(k)$.

This is the third part. We read "determine the growth" as $g(k)=\Theta(\texttt{answer}\ k)$. Known
bounds are $(\sqrt2+o(1))^k<g(k)<(2-c)^k$ [Er81h, p. 173] (see
`erdos_1100.variants.erdos_simonovits`), and $g(k)\leq 3\cdot(3\cdot 2^{-2/3})^k$
[ErTe89, Theorem 1] (see `erdos_1100.variants.erdos_tenenbaum_g`). So $g$ is at most exponential,
the lower bound announced in [Er81h] would make it exponential, and already the base of the
exponential is open.
-/
@[category research open, question value, AMS 11]
theorem erdos_1100.parts.iii :
    (fun k : ℕ ↦ (g k : ℝ)) =Θ[atTop] erdos_1100.parts.iii.answer := by
  sorry

/--
It is trivial that $\tau_\perp(n)\geq \omega(n)$ [ErHa78, p. 480], [ErTe89, (1.9), p. 288]: each
prime divisor of $n$ is the larger member of a coprime pair of consecutive divisors.
-/
@[category textbook, AMS 11]
theorem erdos_1100.variants.omega_le : ∀ n : ℕ, 0 < n → ω n ≤ tauPerp n := by
  intro n hn
  have hf : (Set.ofPred (· ∣ n)).Finite :=
    (Set.finite_Iic n).subset fun d hd => Nat.le_of_dvd hn hd
  have hcard : hf.toFinset.card = n.divisors.card := by
    congr 1
    ext d
    simp [hn.ne']
  have hω : ω n = n.primeFactors.card := by
    rw [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset]
    rfl
  rw [hω]
  -- Each prime factor `p` is the upper member of a coprime pair of consecutive divisors: the
  -- divisor just below `p` is smaller than `p`, hence coprime to it.
  let S := Finset.univ.filter fun i : Fin (n.divisors.card - 1) ↦
    Nat.Coprime (Nat.nth (· ∣ n) i) (Nat.nth (· ∣ n) ((i : ℕ) + 1))
  have hsub : n.primeFactors ⊆
      S.image fun i : Fin (n.divisors.card - 1) => Nat.nth (· ∣ n) ((i : ℕ) + 1) := by
    intro p hp
    obtain ⟨hpp, hpn, -⟩ := Nat.mem_primeFactors.mp hp
    set j := Nat.count (· ∣ n) p with hj
    have h1 : 1 ≤ j := by
      have := Nat.count_strict_mono (p := (· ∣ n)) (one_dvd n) hpp.one_lt
      omega
    have hlt : j < hf.toFinset.card := Nat.count_lt_card hf hpn
    have hnth : Nat.nth (· ∣ n) (j - 1 + 1) = p := by
      rw [Nat.sub_add_cancel h1, hj, Nat.nth_count (p := (· ∣ n)) hpn]
    have hbelow : Nat.nth (· ∣ n) (j - 1) < p := by
      have := Nat.nth_lt_nth_of_lt_card hf (Nat.sub_lt h1 one_pos) hlt
      rwa [hj, Nat.nth_count (p := (· ∣ n)) hpn, ← hj] at this
    have hdvd : Nat.nth (· ∣ n) (j - 1) ∣ n := Nat.nth_mem_of_lt_card hf (by omega)
    have hpos : 0 < Nat.nth (· ∣ n) (j - 1) := Nat.pos_of_dvd_of_pos hdvd hn
    refine Finset.mem_image.mpr ⟨⟨j - 1, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hnth⟩
    show Nat.Coprime (Nat.nth (· ∣ n) (j - 1)) (Nat.nth (· ∣ n) (j - 1 + 1))
    rw [hnth]
    exact ((Nat.Prime.coprime_iff_not_dvd hpp).mpr (Nat.not_dvd_of_pos_of_lt hpos hbelow)).symm
  calc n.primeFactors.card
      ≤ (S.image fun i : Fin (n.divisors.card - 1) => Nat.nth (· ∣ n) ((i : ℕ) + 1)).card :=
        Finset.card_le_card hsub
    _ ≤ S.card := Finset.card_image_le
    _ = tauPerp n := rfl

/--
There is equality $\tau_\perp(n)=\omega(n)$ for infinitely many $n$: Erdős and Hall [ErHa78, p. 480]
note equality when $n=p_1\cdots p_k$ and $p_i>p_1\cdots p_{i-1}$ for $2\leq i\leq k$. Such $n$
exist for every $k$, which we state.
-/
@[category research solved, AMS 11,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000050"]
theorem erdos_1100.variants.eq_omega (k : ℕ) :
    ∃ n : ℕ, Squarefree n ∧ ω n = k ∧ tauPerp n = k := by
  sorry

/--
Erdős and Hall [ErHa78, Theorem 1, p. 480] prove, for all $\epsilon>0$ and sufficiently large $x$,
$$\max_{n<x} \tau_\perp(n) > \exp((\log\log x)^{2-\epsilon}).$$
We write the maximum as: some $n<x$ has $\tau_\perp(n)$ above the bound.
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-14-000011"]
theorem erdos_1100.variants.erdos_hall : ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
    ∃ n : ℕ, (n : ℝ) < x ∧ Real.exp (Real.log (Real.log x) ^ (2 - ε)) < (tauPerp n : ℝ) := by
  sorry

/--
Erdős and Tenenbaum [ErTe89, Theorem 4, p. 289] improved this considerably: for $x\geq 3$,
$$\max_{n\leq x}\tau_\perp(n)\geq \exp\Bigl(\bigl((\log 2)^2+o(1)\bigr)
\frac{\log x}{(\log\log x)^2}\Bigr).$$
We write $o(1)$ as an arbitrarily small $\delta>0$ and the maximum as: some $n\leq x$ has
$\tau_\perp(n)$ above the bound.
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-14-000011"]
theorem erdos_1100.variants.erdos_tenenbaum_max : ∀ δ : ℝ, 0 < δ → ∀ᶠ x : ℝ in atTop,
    ∃ n : ℕ, (n : ℝ) ≤ x ∧
      Real.exp (((Real.log 2) ^ 2 - δ) * Real.log x / (Real.log (Real.log x)) ^ 2) ≤
        (tauPerp n : ℝ) := by
  sorry

/--
Erdős and Tenenbaum [ErTe89, Corollary 2, p. 288] proved that for almost all $n$ (that is, on a set
of density $1$)
$$(\log n)^{\log 3-1+o(1)}\leq \tau_\perp(n)\leq (\log n)^{\log 2-1/2+o(1)}.$$
The paper credits the upper bound to an earlier work of the same authors (Bull. Soc. Math. France
111 (1983)). We write $o(1)$ as: for every $\epsilon>0$ the set of $n$ with
both bounds, with exponents shifted by $\mp\epsilon$, has density $1$.
-/
@[category research solved, AMS 11]
theorem erdos_1100.variants.normal_order : ∀ ε : ℝ, 0 < ε →
    {n : ℕ | Real.log n ^ (Real.log 3 - 1 - ε) ≤ (tauPerp n : ℝ) ∧
      (tauPerp n : ℝ) ≤ Real.log n ^ (Real.log 2 - 1 / 2 + ε)}.HasDensity 1 := by
  sorry

/--
Erdős and Simonovits (see [Er81h, p. 173]) proved
$$(2^{1/2}+o(1))^k < g(k) < (2-c)^k$$
for some constant $c>0$. We write the lower bound as: every fixed $0\leq r<\sqrt2$ satisfies
$r^k<g(k)$ for all large $k$, and the upper bound for all large $k$.

[Er81h] announces this without proof, and [ErTe89, p. 291] calls the argument of Erdős and
Simonovits for squarefree $n$, which it uses for the upper bound, unpublished. The upper bound also
follows from `erdos_1100.variants.erdos_tenenbaum_g`.
-/
@[category research solved, AMS 11]
theorem erdos_1100.variants.erdos_simonovits :
    (∀ r : ℝ, 0 ≤ r → r < Real.sqrt 2 → ∀ᶠ k : ℕ in atTop, r ^ k < (g k : ℝ)) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, (g k : ℝ) < (2 - c) ^ k := by
  sorry

/--
For squarefree $n$ with $\omega(n)=k$ the bound $f(n)\leq 3\tau(n)B_1^{\omega_1(n)}$ of
[ErTe89, Theorem 1, (1.3), p. 287], with $B_1=3\cdot 2^{-5/3}$, gives
$$g(k)\leq 3\left(3\cdot 2^{-2/3}\right)^k,$$
and $3\cdot 2^{-2/3}=1.88988\ldots<2$.
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-14-000011"]
theorem erdos_1100.variants.erdos_tenenbaum_g (k : ℕ) :
    (g k : ℝ) ≤ 3 * (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ k := by
  have hbound : ∀ n : ℕ, Squarefree n → ω n = k →
      (tauPerp n : ℝ) ≤ 3 * (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ k := by
    intro n hsq hωn
    have hn0 : n ≠ 0 := hsq.ne_zero
    have hf : {d : ℕ | d ∣ n}.Finite :=
      (Nat.divisors n).finite_toSet.subset fun _ hd => Nat.mem_divisors.mpr ⟨hd, hn0⟩
    have hf_card : hf.toFinset.card = n.divisors.card := by
      congr 1; ext d; simp [Nat.mem_divisors, hn0]
    have hω_eq : ∀ m : ℕ, ω m = m.primeFactors.card := fun m => by
      rw [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset]; rfl
    have hk : n.primeFactors.card = k := by rw [← hω_eq, hωn]
    let d : ℕ → ℕ := Nat.nth (· ∣ n)
    have hd_dvd : ∀ j < n.divisors.card, d j ∣ n := fun j hj =>
      Nat.nth_mem_of_lt_card hf (by omega)
    have hd_lt : ∀ i j, i < j → j < n.divisors.card → d i < d j := fun i j hij hj =>
      Nat.nth_lt_nth_of_lt_card hf hij (by omega)
    let S := Finset.univ.filter fun i : Fin (n.divisors.card - 1) ↦
      Nat.Coprime (d i) (d ((i : ℕ) + 1))
    let f₁ : Fin (n.divisors.card - 1) → ℕ := fun i => d i
    let f₂ : Fin (n.divisors.card - 1) → ℕ := fun i => d ((i : ℕ) + 1)
    let f₃ : Fin (n.divisors.card - 1) → ℕ := fun i => n / (f₁ i * f₂ i)
    let A := n.divisors.filter fun m => 3 * m.primeFactors.card ≤ k
    have hmul_dvd : ∀ i ∈ S, f₁ i * f₂ i ∣ n := fun i hi =>
      (Finset.mem_filter.mp hi).2.mul_dvd_of_dvd_of_dvd
        (hd_dvd i (by omega)) (hd_dvd (i + 1) (by omega))
    have hcover : ∀ i ∈ S, f₁ i ∈ A ∨ f₂ i ∈ A ∨ f₃ i ∈ A := by
      intro i hi
      have h1d : f₁ i ∣ n := hd_dvd i (by omega)
      have h2d : f₂ i ∣ n := hd_dvd (i + 1) (by omega)
      have h12d : f₁ i * f₂ i ∣ n := hmul_dvd i hi
      have h3d : f₃ i ∣ n := Nat.div_dvd_of_dvd h12d
      have hmul_eq : f₁ i * f₂ i * f₃ i = n := Nat.mul_div_cancel' h12d
      have hpf_add : ∀ a b : ℕ, Squarefree (a * b) →
          (a * b).primeFactors.card = a.primeFactors.card + b.primeFactors.card := by
        intro a b hab
        have ha0 : a ≠ 0 := fun h => hab.ne_zero (by simp [h])
        have hb0 : b ≠ 0 := fun h => hab.ne_zero (by simp [h])
        rw [Nat.primeFactors_mul ha0 hb0, Finset.card_union_of_disjoint]
        rw [Finset.disjoint_left]
        intro p hpa hpb
        have hpp := Nat.prime_of_mem_primeFactors hpa
        exact hpp.not_isUnit (hab p (mul_dvd_mul (Nat.dvd_of_mem_primeFactors hpa)
          (Nat.dvd_of_mem_primeFactors hpb)))
      have hsq12 : Squarefree (f₁ i * f₂ i) := hsq.squarefree_of_dvd h12d
      have hsum : (f₁ i).primeFactors.card + (f₂ i).primeFactors.card +
          (f₃ i).primeFactors.card = k := by
        rw [← hpf_add (f₁ i) (f₂ i) hsq12,
          ← hpf_add (f₁ i * f₂ i) (f₃ i) (hmul_eq.symm ▸ hsq), hmul_eq, hk]
      have h1m : f₁ i ∈ n.divisors := Nat.mem_divisors.mpr ⟨h1d, hn0⟩
      have h2m : f₂ i ∈ n.divisors := Nat.mem_divisors.mpr ⟨h2d, hn0⟩
      have h3m : f₃ i ∈ n.divisors := Nat.mem_divisors.mpr ⟨h3d, hn0⟩
      by_cases h1 : 3 * (f₁ i).primeFactors.card ≤ k
      · exact Or.inl (Finset.mem_filter.mpr ⟨h1m, h1⟩)
      · by_cases h2 : 3 * (f₂ i).primeFactors.card ≤ k
        · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨h2m, h2⟩))
        · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨h3m, by omega⟩))
    have hinj₁ : Set.InjOn f₁ S := fun i _ j _ hij => by
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · exact (hd_lt i j hlt (by omega)).ne hij
      · exact (hd_lt j i hlt (by omega)).ne hij.symm
    have hinj₂ : Set.InjOn f₂ S := fun i _ j _ hij => by
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · exact (hd_lt (i + 1) (j + 1) (by omega) (by omega)).ne hij
      · exact (hd_lt (j + 1) (i + 1) (by omega) (by omega)).ne hij.symm
    have hinj₃ : Set.InjOn f₃ S := fun i hi j hj hij => by
      by_contra hne
      have heq : f₁ i * f₂ i = f₁ j * f₂ j := by
        have h1 : f₁ i * f₂ i * f₃ i = n := Nat.mul_div_cancel' (hmul_dvd i hi)
        have h2 : f₁ j * f₂ j * f₃ j = n := Nat.mul_div_cancel' (hmul_dvd j hj)
        have h3pos : 0 < f₃ i := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd (hmul_dvd i hi))
          (Nat.pos_of_ne_zero hn0)
        rw [← hij] at h2
        exact Nat.eq_of_mul_eq_mul_right h3pos (h1.trans h2.symm)
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · exact (Nat.mul_lt_mul_of_lt_of_lt (hd_lt i j hlt (by omega))
          (hd_lt (i + 1) (j + 1) (by omega) (by omega))).ne heq
      · exact (Nat.mul_lt_mul_of_lt_of_lt (hd_lt j i hlt (by omega))
          (hd_lt (j + 1) (i + 1) (by omega) (by omega))).ne heq.symm
    have hS_le : S.card ≤ 3 * A.card := by
      let S₁ := S.filter fun i => f₁ i ∈ A
      let S₂ := S.filter fun i => f₂ i ∈ A
      let S₃ := S.filter fun i => f₃ i ∈ A
      have hsub : S ⊆ S₁ ∪ (S₂ ∪ S₃) := fun i hi => by
        rcases hcover i hi with h | h | h
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, h⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, h⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, h⟩))
      have hc1 : S₁.card ≤ A.card := Finset.card_le_card_of_injOn f₁
        (fun i hi => (Finset.mem_filter.mp hi).2) (hinj₁.mono (Finset.filter_subset _ _))
      have hc2 : S₂.card ≤ A.card := Finset.card_le_card_of_injOn f₂
        (fun i hi => (Finset.mem_filter.mp hi).2) (hinj₂.mono (Finset.filter_subset _ _))
      have hc3 : S₃.card ≤ A.card := Finset.card_le_card_of_injOn f₃
        (fun i hi => (Finset.mem_filter.mp hi).2) (hinj₃.mono (Finset.filter_subset _ _))
      have hu := (Finset.card_le_card hsub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
      omega
    let B := n.primeFactors.powerset.filter fun T => 3 * T.card ≤ k
    have hA_le : A.card ≤ B.card := by
      refine Finset.card_le_card_of_injOn Nat.primeFactors
        (fun m hm => ?_) (fun a ha b hb hab => ?_)
      · obtain ⟨hm_div, hm_card⟩ := Finset.mem_filter.mp hm
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hm_div) hn0), hm_card⟩
      · have ha_sq : Squarefree a :=
          hsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ha).1)
        have hb_sq : Squarefree b :=
          hsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hb).1)
        rw [← Nat.prod_primeFactors_of_squarefree ha_sq,
          ← Nat.prod_primeFactors_of_squarefree hb_sq, hab]
    have hB_le : (B.card : ℝ) ≤ (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ k := by
      have hterm : ∀ T ∈ B,
          (1 : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) / 3) * (1 / 2 : ℝ) ^ T.card := by
        intro T hT
        have hTc : (T.card : ℝ) ≤ (k : ℝ) / 3 := by
          have := (Finset.mem_filter.mp hT).2
          have : (3 : ℝ) * (T.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
          linarith
        have hpow : (2 : ℝ) ^ T.card ≤ (2 : ℝ) ^ ((k : ℝ) / 3) := by
          rw [← Real.rpow_natCast (2 : ℝ) T.card]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hTc
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ T.card := by positivity
        rw [one_div, inv_pow, ← div_eq_mul_inv, one_le_div h2pos]
        exact hpow
      have hsum1 : (B.card : ℝ) ≤
          (2 : ℝ) ^ ((k : ℝ) / 3) * ∑ T ∈ B, (1 / 2 : ℝ) ^ T.card := by
        rw [Finset.mul_sum]
        calc (B.card : ℝ) = ∑ _ ∈ B, (1 : ℝ) := by simp
          _ ≤ ∑ T ∈ B, (2 : ℝ) ^ ((k : ℝ) / 3) * (1 / 2 : ℝ) ^ T.card :=
            Finset.sum_le_sum hterm
      have hsum2 : ∑ T ∈ B, (1 / 2 : ℝ) ^ T.card ≤
          ∑ T ∈ n.primeFactors.powerset, (1 / 2 : ℝ) ^ T.card :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => by positivity)
      have hpowerset :
          ∑ T ∈ n.primeFactors.powerset, (1 / 2 : ℝ) ^ T.card = (3 / 2 : ℝ) ^ k := by
        have hprod := Finset.prod_one_add (s := n.primeFactors) (f := fun _ => (1 / 2 : ℝ))
        simp only [Finset.prod_const, hk] at hprod
        rw [← hprod]; norm_num
      have halg : (2 : ℝ) ^ ((k : ℝ) / 3) * (3 / 2 : ℝ) ^ k =
          (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ k := by
        rw [div_pow, div_pow, ← Real.rpow_natCast (2 : ℝ) k,
          ← Real.rpow_natCast ((2 : ℝ) ^ ((2 : ℝ) / 3)) k,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have h2ne : (2 : ℝ) ^ (k : ℝ) ≠ 0 := by positivity
        have h23ne : (2 : ℝ) ^ ((2 : ℝ) / 3 * (k : ℝ)) ≠ 0 := by positivity
        rw [mul_div_assoc', div_eq_div_iff h2ne h23ne]
        rw [mul_assoc, mul_comm ((3 : ℝ) ^ k), ← mul_assoc,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), mul_comm ((3 : ℝ) ^ k)]
        congr 1; congr 1; ring
      calc (B.card : ℝ)
          ≤ (2 : ℝ) ^ ((k : ℝ) / 3) * ∑ T ∈ B, (1 / 2 : ℝ) ^ T.card := hsum1
        _ ≤ (2 : ℝ) ^ ((k : ℝ) / 3) *
              ∑ T ∈ n.primeFactors.powerset, (1 / 2 : ℝ) ^ T.card :=
          mul_le_mul_of_nonneg_left hsum2 (by positivity)
        _ = (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ k := by rw [hpowerset, halg]
    have htau : (tauPerp n : ℝ) ≤ 3 * (B.card : ℝ) := by
      have : tauPerp n ≤ 3 * B.card := hS_le.trans (Nat.mul_le_mul_left 3 hA_le)
      exact_mod_cast this
    exact htau.trans (mul_le_mul_of_nonneg_left hB_le (by norm_num))
  let T : Set ℕ := {t : ℕ | ∃ n : ℕ, Squarefree n ∧ ω n = k ∧ tauPerp n = t}
  have hT_bdd : BddAbove T := by
    refine ⟨⌈3 * (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ k⌉₊, ?_⟩
    rintro t ⟨n, hsq, hωn, rfl⟩
    exact_mod_cast (hbound n hsq hωn).trans (Nat.le_ceil _)
  by_cases hne : T.Nonempty
  · obtain ⟨n, hsq, hωn, hteq⟩ := Nat.sSup_mem hne hT_bdd
    change ((sSup T : ℕ) : ℝ) ≤ _
    rw [← hteq]
    exact hbound n hsq hωn
  · have h0 : g k = 0 := by
      change sSup T = 0
      rw [Set.not_nonempty_iff_eq_empty.mp hne]
      simp
    rw [h0]; simp; positivity

end Erdos1100
