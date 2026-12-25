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
# Hardness versus Randomness (Impagliazzo–Wigderson)

The **Hardness versus Randomness** paradigm, initiated by Nisan and Wigderson [NiWi94] and brought
to its optimal worst-case form by Impagliazzo and Wigderson [ImWi97], establishes that strong
circuit lower bounds for exponential-time computable languages yield deterministic polynomial-time
pseudorandom generators (PRGs) capable of fully derandomizing $\mathrm{BPP}$.

Specifically, two landmark classical theorems connect the open conjectures formalized below:
1. **PRG derandomization of $\mathrm{BPP}$** ([NiWi94, §2]): if every polynomial-time verifier
   $V(x, r)$ using $p(|x|)$ random bits is $< 1/6$-fooled by a polynomial-time generator
   $G(1^{|x|}, i)$ over $q(|x|)$ seeds (`HasPolyTimePRG` below), then taking the strict majority
   vote over all $q(|x|)$ seeds deterministically decides any language in $\mathrm{BPP}$ (see the
   proved arithmetic lemma `majority_eq_of_bpp_and_fooling`), yielding $\mathrm{P} = \mathrm{BPP}$.
2. **Hardness-to-randomness** ([ImWi97, Theorem 2]; using the Nisan–Wigderson generator
   construction [NiWi94, §2] combined with worst-case-to-average-case hardness amplification via
   derandomized XOR/error-correcting codes): if there exists a language
   $L \in \mathrm{E} = \mathrm{DTIME}(2^{O(n)})$ requiring Boolean circuits of size $2^{\Omega(n)}$
   on all sufficiently large input lengths (`ExpHardFunctionExists`), then there exist logarithmic-seed
   polynomial-time circuit PRGs fooling polynomial-size circuits—which specialize directly to
   `HasPolyTimePRG`—and consequently $\mathrm{P} = \mathrm{BPP}$ ([ImWi97, Theorem 2]).

Both the existence of polynomial-time PRGs fooling $\mathrm{BPP}$ verifiers (`exists_polyTime_prg`)
and the exponential circuit lower bound for $\mathrm{E}$
(`impagliazzo_wigderson_exp_circuit_lower_bound`) remain major open conjectures.

*References:*
- [Wikipedia, BPP (complexity)](https://en.wikipedia.org/wiki/BPP_(complexity))
- [ImWi97] Impagliazzo, R. and Wigderson, A. (1997). "P = BPP if E requires exponential circuits:
  Derandomizing the XOR lemma." *Proceedings of the 29th Annual ACM Symposium on Theory of
  Computing (STOC)*, pp. 220--229.
- [NiWi94] Nisan, N. and Wigderson, A. (1994). "Hardness vs randomness." *Journal of Computer and
  System Sciences*, 49(2):149--167.
- [BaFoNiWi93] Babai, L., Fortnow, L., Nisan, N., and Wigderson, A. (1993). "BPP has
  subexponential time simulations unless EXPTIME has publishable proofs." *Computational
  Complexity*, 3(4):307--318.
- [ArBa09] Arora, S. and Barak, B. (2009). *Computational Complexity: A Modern Approach*.
  Cambridge University Press, Chapters 19 and 20.
-/

@[expose] public section

namespace HardnessVsRandomness

/--
**Verifier-specific formulation** of polynomial-time pseudorandom generators with polynomially many
seeds that $< 1/6$-fool every polynomial-time verifier `V (x, r)` using `p (|x|)` random bits:
for each verifier `V` and polynomial randomness bound `p`, there exist a polynomial seed-count
bound `q` and a polynomial-time generator `G (1^|x|, i)` producing `p (|x|)`-bit strings over
`i < q (|x|)` whose acceptance frequency differs from the uniform distribution by strictly less
than $1/6$.

*Relation to Nisan–Wigderson circuit PRGs ([NiWi94, §2]):* Nisan and Wigderson define a single
generator family fooling all Boolean circuits of a given size bound $s$ with distinguishing error
$< 1/s$. Here the generator `G` is allowed to depend on `(p, V)` and the error threshold is fixed
at $1/6$. Any polynomial-time circuit PRG with logarithmic seed length specializes to this
statement: given a polynomial-time verifier `V` and randomness bound `p`, simulating `V` on inputs
of length `n` and hardwiring `x ∈ {0, 1}^n` yields for each `x` a Boolean circuit in the random
bits `r` of polynomial size `s(n) ≥ 7`, so evaluating the circuit PRG at size bound `s(n)` produces
a polynomial-time generator over polynomially many seeds whose error is `< 1 / s(n) < 1/6`.
-/
def HasPolyTimePRG : Prop :=
  ∀ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    ComplexityTheory.IsPolyTime V →
    ∃ (q : Polynomial ℕ) (G : List Bool × ℕ → List Bool),
      ComplexityTheory.IsPolyTime G ∧
      ∀ x : List Bool,
        0 < q.eval x.length ∧
        (∀ i < q.eval x.length,
          (G (List.replicate x.length true, i)).length = p.eval x.length) ∧
        6 * |((2 ^ p.eval x.length : ℤ) *
            (((Finset.range (q.eval x.length)).filter
              fun i => V (x, G (List.replicate x.length true, i)) = true).card : ℤ) -
          ((q.eval x.length : ℕ) : ℤ) *
            ((Finset.univ.filter
              fun r : Fin (p.eval x.length) → Bool => V (x, List.ofFn r) = true).card : ℤ))| <
          ((q.eval x.length : ℕ) : ℤ) * (2 ^ p.eval x.length : ℤ)

/--
A single gate in a $B_2$ Boolean circuit over `w` previously available wires: either a Boolean
constant or an arbitrary binary Boolean operation applied to two earlier wires.
-/
inductive Gate (w : ℕ) where
  | const (b : Bool)
  | binary (op : Bool → Bool → Bool) (i j : Fin w)

/--
A straight-line $B_2$ Boolean circuit on `n` input wires with `k` internal gates.
The `j`-th gate reads from the `n` input wires and the first `j` gates, ensuring acyclicity;
the output is either a constant bit or one of the `n + k` wires.
-/
structure Circuit (n k : ℕ) where
  /-- The `j`-th internal gate of the circuit. -/
  gates : (j : Fin k) → Gate (n + j.val)
  /-- The designated output of the circuit. -/
  output : Bool ⊕ Fin (n + k)

/-- Evaluate wire `w < n + k` of circuit `c` on input assignment `x : Fin n → Bool`. -/
def Circuit.evalWire {n k : ℕ} (c : Circuit n k) (x : Fin n → Bool) :
    (w : ℕ) → w < n + k → Bool
  | w, hw =>
    if h : w < n then
      x ⟨w, h⟩
    else
      let j : Fin k := ⟨w - n, by omega⟩
      match c.gates j with
      | .const b => b
      | .binary op i₁ i₂ =>
        op (c.evalWire x i₁.val (by omega)) (c.evalWire x i₂.val (by omega))
termination_by w => w
decreasing_by all_goals omega

/-- Evaluate the output bit of a $B_2$ circuit `c : Circuit n k` on `x : Fin n → Bool`. -/
def Circuit.eval {n k : ℕ} (c : Circuit n k) (x : Fin n → Bool) : Bool :=
  match c.output with
  | .inl b => b
  | .inr w => c.evalWire x w.val w.isLt

/--
A decision problem `f : List Bool → Bool` has $B_2$ circuit size bounded by `s : ℕ → ℕ` if for
every input length `n`, there exists a $B_2$ circuit with at most `s n` gates computing `f` on
all inputs of length `n`.
-/
def HasCircuitSize (f : ComplexityTheory.DecisionProblem) (s : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∃ (k : ℕ) (c : Circuit n k),
    k ≤ s n ∧ ∀ x : Fin n → Bool, c.eval x = f (List.ofFn x)

/--
The linear-exponential deterministic time class $\mathrm{E} = \mathrm{DTIME}(2^{O(n)})$,
characterized via polynomial-time computability when the input `x` is accompanied by a unary
padding string of length $2^{|x|}$.
-/
def InE (L : ComplexityTheory.DecisionProblem) : Prop :=
  ∃ F : List Bool × List Bool → Bool,
    ComplexityTheory.IsPolyTime F ∧
    ∀ x : List Bool, F (x, List.replicate (2 ^ x.length) true) = L x

/--
The Impagliazzo–Wigderson exponential circuit lower-bound hypothesis: there exists a decision
problem $L \in \mathrm{E} = \mathrm{DTIME}(2^{O(n)})$ and constants $d > 0$ and $N$ such that
for all input lengths $n \ge N$, no $B_2$ Boolean circuit with at most $2^{\lfloor n / d \rfloor}$
gates computes $L$ on $\{0, 1\}^n$.
-/
def ExpHardFunctionExists : Prop :=
  ∃ L : ComplexityTheory.DecisionProblem,
    InE L ∧
    ∃ (d N : ℕ), 0 < d ∧
      ∀ n ≥ N, ∀ (k : ℕ) (c : Circuit n k),
        k ≤ 2 ^ (n / d) → ∃ x : Fin n → Bool, c.eval x ≠ L (List.ofFn x)

/--
**Polynomial-Time Pseudorandom Generator Conjecture for $\mathrm{BPP}$** (verifier-specific
formulation specializing Nisan–Wigderson circuit PRGs [NiWi94, §2]).

Every polynomial-time randomized verifier with polynomial randomness admits a polynomial-time
pseudorandom generator over polynomially many seeds that fools it with error strictly less than
$1/6$. Any logarithmic-seed circuit PRG in the sense of [NiWi94, §2] implies this statement by
hardwiring `x` into a polynomial-size circuit for `V (x, ·)` and choosing a polynomial size bound
`s(|x|) ≥ 7`.
-/
@[category research open, AMS 68]
theorem exists_polyTime_prg : HasPolyTimePRG := by
  sorry

/--
**Impagliazzo–Wigderson Exponential Circuit Lower Bound Conjecture** ([ImWi97, Theorem 2]).

There exists a language in $\mathrm{E} = \mathrm{DTIME}(2^{O(n)})$ requiring $B_2$ Boolean circuits
of size $2^{\Omega(n)}$ on all sufficiently large input lengths.
-/
@[category research open, AMS 68]
theorem impagliazzo_wigderson_exp_circuit_lower_bound : ExpHardFunctionExists := by
  sorry

/--
Exact integer majority lemma underlying PRG derandomization of $\mathrm{BPP}$: if a verifier
accepts at least $2/3$ of uniform random strings when `b = true` and at most $1/3$ when
`b = false`, and a generator over `q > 0` seeds fools the verifier within strictly less than
$1/6$, then the strict majority vote over the `q` pseudorandom seeds equals `b`.
-/
@[category API, AMS 68]
theorem majority_eq_of_bpp_and_fooling {q m hitsU hitsG : ℕ} {b : Bool}
    (hb :
      (b = true → 2 * 2 ^ m ≤ 3 * hitsU) ∧
      (b = false → 3 * hitsU ≤ 2 ^ m))
    (hfool :
      6 * |((2 ^ m : ℤ) * (hitsG : ℤ) - (q : ℤ) * (hitsU : ℤ))| <
        (q : ℤ) * (2 ^ m : ℤ)) :
    decide (q < 2 * hitsG) = b := by
  have h2 : (0 : ℤ) < (2 ^ m : ℤ) := by positivity
  have hlt1 :
      6 * ((2 ^ m : ℤ) * (hitsG : ℤ) - (q : ℤ) * (hitsU : ℤ)) < (q : ℤ) * (2 ^ m : ℤ) := by
    linarith [le_abs_self ((2 ^ m : ℤ) * (hitsG : ℤ) - (q : ℤ) * (hitsU : ℤ))]
  have hlt2 :
      -(6 * ((2 ^ m : ℤ) * (hitsG : ℤ) - (q : ℤ) * (hitsU : ℤ))) < (q : ℤ) * (2 ^ m : ℤ) := by
    linarith [neg_le_abs ((2 ^ m : ℤ) * (hitsG : ℤ) - (q : ℤ) * (hitsU : ℤ))]
  cases b with
  | true =>
    have hU : (2 : ℤ) * (2 ^ m : ℤ) ≤ 3 * (hitsU : ℤ) := by
      exact_mod_cast hb.1 rfl
    have hmul : (q : ℤ) * (2 ^ m : ℤ) < 2 * (hitsG : ℤ) * (2 ^ m : ℤ) := by nlinarith
    have hq_lt : (q : ℤ) < 2 * (hitsG : ℤ) := by nlinarith
    have hq_nat : q < 2 * hitsG := by exact_mod_cast hq_lt
    simp [hq_nat]
  | false =>
    have hU : 3 * (hitsU : ℤ) ≤ (2 ^ m : ℤ) := by
      exact_mod_cast hb.2 rfl
    have hmul : 2 * (hitsG : ℤ) * (2 ^ m : ℤ) < (q : ℤ) * (2 ^ m : ℤ) := by nlinarith
    have hq_gt : 2 * (hitsG : ℤ) < (q : ℤ) := by nlinarith
    have hq_nat : ¬(q < 2 * hitsG) := by omega
    simp [hq_nat]

/-- Circuit-size upper bounds are monotone in the size function `s`. -/
@[category API, AMS 68]
theorem hasCircuitSize_mono {f : ComplexityTheory.DecisionProblem} {s₁ s₂ : ℕ → ℕ}
    (hs : ∀ n, s₁ n ≤ s₂ n) (hf : HasCircuitSize f s₁) : HasCircuitSize f s₂ := by
  intro n
  rcases hf n with ⟨k, c, hk, heval⟩
  exact ⟨k, c, hk.trans (hs n), heval⟩

/-- An almost-everywhere circuit lower bound rules out a matching `HasCircuitSize` upper bound. -/
@[category API, AMS 68]
theorem not_hasCircuitSize_of_eventually_hard {L : ComplexityTheory.DecisionProblem}
    {s : ℕ → ℕ} {N : ℕ}
    (h : ∀ n ≥ N, ∀ (k : ℕ) (c : Circuit n k),
      k ≤ s n → ∃ x : Fin n → Bool, c.eval x ≠ L (List.ofFn x)) :
    ¬ HasCircuitSize L s := by
  intro hcs
  rcases hcs N with ⟨k, c, hk, heval⟩
  rcases h N le_rfl k c hk with ⟨x, hx⟩
  exact hx (heval x)

/-- Sanity check: the constant-false language is computed by $0$-gate circuits. -/
@[category test, AMS 68]
theorem const_false_hasCircuitSize_zero :
    HasCircuitSize (fun _ : List Bool => false) (fun _ => 0) :=
  fun _ => ⟨0, ⟨fun j => j.elim0, .inl false⟩, le_rfl, fun _ => rfl⟩

/-- Sanity check: the constant-true language is computed by $0$-gate circuits. -/
@[category test, AMS 68]
theorem const_true_hasCircuitSize_zero :
    HasCircuitSize (fun _ : List Bool => true) (fun _ => 0) :=
  fun _ => ⟨0, ⟨fun j => j.elim0, .inl true⟩, le_rfl, fun _ => rfl⟩

end HardnessVsRandomness
