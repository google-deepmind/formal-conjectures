/-
Copyright 2025 The Formal Conjectures Authors.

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
# Erdős Problem 155

*Reference:* [erdosproblems.com/155](https://www.erdosproblems.com/155)
-/

@[expose] public section

open Filter

namespace Erdos155

/--
Let $F(N)$ be the size of the largest Sidon subset of $\{1, \dots, N\}$.
-/
noncomputable abbrev F (N : ℕ) : ℕ := Finset.maxSidonSubsetCard (Finset.Icc 1 N)

/--
Is it true that for every $k \geq 1$ we have
$$
F(N + k) \leq F(N) + 1
$$
for all sufficiently large $N$?
-/
@[category research open, question, AMS 5]
theorem erdos_155 : ∀ k ≥ 1, ∀ᶠ N in atTop, F (N + k) ≤ F N + 1 := by
  sorry

-- TODO: This may even hold with $k \approx ε * N ^ (1 / 2)$.

/-- The two-step case holds for every positive interval length. Having both endpoint
pairs would give two occurrences of the same positive difference. -/
@[category research solved, AMS 5]
theorem erdos_155.variants.two_steps (N : ℕ) (hN : 1 ≤ N) : F (N + 2) ≤ F N + 1 := by
  apply Finset.sup_le
  intro A hA
  obtain ⟨hsub, hs⟩ := Finset.mem_filter.mp hA
  have limits (a) (ha : a ∈ A) := Finset.mem_Icc.mp (Finset.mem_powerset.mp hsub ha)
  obtain ⟨r,d,hw⟩ : ∃ r d : ℕ, ∀ a ∈ A, a ≠ r → d < a ∧ a ≤ N + d := by
    by_cases h₁ : 1 ∈ A
    · by_cases h₂ : 2 ∈ A
      · by_cases h₃ : N+1 ∈ A
        · have h₄ : N+2 ∉ A := by
            intro h
            have := hs 1 h₁ 2 h₂ (N+2) h (N+1) h₃ (by omega)
            omega
          exact ⟨N+1, 0, fun a ha hr => by have := limits a ha; grind⟩
        · exact ⟨N+2, 0, fun a ha hr => by have := limits a ha; grind⟩
      · exact ⟨1, 2, fun a ha hr => by have := limits a ha; grind⟩
    · exact ⟨2, 2, fun a ha hr => by have := limits a ha; grind⟩
  let f := fun a : ℕ => a - d
  have win (x) (hx : x ∈ A.erase r) := hw x (Finset.mem_of_mem_erase hx) (Finset.mem_erase.mp hx).1
  have inj : Set.InjOn f (↑(A.erase r) : Set ℕ) := by
    intro x hx y hy he
    have h₁ := win x hx
    have h₂ := win y hy
    dsimp [f] at he; omega
  have hb : (A.erase r).card ≤ F N := by
    rw [← Finset.card_image_of_injOn inj]
    apply Finset.le_sup
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
    · intro a ha
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      have := win x hx
      simp only [Finset.mem_Icc, f]; omega
    · intro a ha b hb c hc e he h
      simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_erase, f] at ha hb hc he
      obtain ⟨x,⟨xr,hx⟩,rfl⟩ := ha
      obtain ⟨y,⟨yr,hy⟩,rfl⟩ := hb
      obtain ⟨z,⟨zr,hz⟩,rfl⟩ := hc
      obtain ⟨w,⟨wr,hw'⟩,rfl⟩ := he
      have eq : x + z = y + w := by
        have h₁ := hw x hx xr
        have h₂ := hw y hy yr
        have h₃ := hw z hz zr
        have h₄ := hw w hw' wr
        omega
      rcases hs x hx y hy z hz w hw' eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  by_cases hr : r ∈ A
  · rw [Finset.card_erase_of_mem hr] at hb; omega
  · rw [Finset.erase_eq_of_notMem hr] at hb; omega

end Erdos155
