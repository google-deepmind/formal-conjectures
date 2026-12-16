import PrimeBlocks
import PrimeWitness

/-! Green 44 with sets of residues encoded by duplicate-free lists of least representatives. -/
namespace Green44List

def survivors (N : Nat) (p : Fin 1000 → Nat) (A : Fin 1000 → List Nat) : List Nat :=
  (List.range' 1 N).filter fun x => decide (∀ i, x % p i ∉ A i)

def Claim : Prop :=
  ∀ (N : Nat) (p : Fin 1000 → Nat) (A : Fin 1000 → List Nat),
    (∀ i, PrimeWitness.Prime (p i)) →
    (∀ i j, i < j → p i < p j) →
    (p 999)^10 < N^9 →
    (∀ i, (A i).Nodup ∧ (∀ x ∈ A i, x < p i) ∧ (A i).length = p i / 2) →
    10 * (survivors N p A).length ≤ N

open PrimeBlocks PrimeWitness

theorem refute (p : Fin 1000 → Nat)
    (hp : ∀ i, 100000 < p i ∧ p i < 112000)
    (pr : ∀ i, PrimeWitness.Prime (p i))
    (inc : ∀ i j, i < j → p i < p j) : ¬ Claim := by
  intro h
  obtain ⟨hpow,hlen,hgt⟩ := sieve_failure p hp
  have bad := h 420000 p (fun i => forbidden (p i))
    pr inc hpow
    (fun i => ⟨forbidden_nodup _, fun x hx => ((forbidden_mem _ _).mp hx).2, hlen i⟩)
  exact Nat.not_le_of_lt hgt bad

theorem counterexample : ¬ Claim :=
  refute primes (fun i => ⟨(bounds i).1, (bounds i).2.1⟩)
    (fun i => (bounds i).2.2) increasing

#print axioms refute
#print axioms counterexample
end Green44List
