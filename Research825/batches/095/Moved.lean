import FormalConjectures.Wikipedia.NonInnerAutomorphism

/-! Sufficient criterion using motion of a central element. -/
namespace Batch095

theorem moved_center {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    (φ : MulAut G) (hpow : φ ^ p = 1)
    (z : G) (hz : z ∈ Subgroup.center G) (hm : φ z ≠ z) :
    φ ∉ (MulAut.conj (G := G)).range ∧ orderOf φ = p := by
  have hn : φ ∉ (MulAut.conj (G := G)).range := by
    rintro ⟨g, rfl⟩
    apply hm
    rw [MulAut.conj_apply, Subgroup.mem_center_iff.mp hz g, mul_inv_cancel_right]
  exact ⟨hn, (NonInnerAutomorphism.nonInner_orderOf_eq_prime_iff hp hn).mpr hpow⟩

#print axioms NonInnerAutomorphism.nonInner_orderOf_eq_prime_iff
#print axioms moved_center

end Batch095
