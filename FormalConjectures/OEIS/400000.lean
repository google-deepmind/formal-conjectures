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

# The city-building sequence $a(n)$

$a(n)$ is the height $h$ of the shortest building which can see exactly $h$ earlier buildings.
A building $a(j)$ "sees" an earlier building $a(i)$ if every intermediate building
$a(k), i < k < j$, has its top $(k, a(k))$ on or below the straight line joining
$(i, a(i))$ and $(j, a(j))$.

*References:*
- [A400000](https://oeis.org/A400000)
- [arxiv/0810.0920](https://arxiv.org/abs/0810.0920) *From time series to complex networks: the visibility graph* by Lacasa et al.
-/

@[expose] public section

namespace OeisA400000

/--
Let $p₀, p, p₁$ be points in the plane $ℕ × ℕ$, with increasing $x$-coordinates $x₀ < x < x₁$.
We say the point $p$ lies below (or on) the straight line joining points $p₀$ and $p₁$ whenever
the slope of the line from $p₀$ to $p$ is less than or equal to
the slope of the line from $p$ to $p₁$.
This is formalized using cross-multiplication to avoid division by zero.
-/
@[category API, AMS 11]
def point_on_or_below_line (p : ℕ × ℕ) (p₀ : ℕ × ℕ) (p₁ : ℕ × ℕ)
(_ : p₀.1 < p.1 := by omega) (_ : p.1 < p₁.1 := by omega) : Bool :=
  let (x₀, y₀) : (ℤ × ℤ) := (↑p₀.1, ↑p₀.2)
  let (x , y ) : (ℤ × ℤ) := (↑p.1, ↑p.2)
  let (x₁, y₁) : (ℤ × ℤ) := (↑p₁.1, ↑p₁.2)
  (x₁ - x) * (y - y₀) ≤ (x - x₀) * (y₁ - y)

/--
  Can building $n$ see building $m (m < n)$, given a list of building heights
  for all points $0 ≤ k ≤ n$ (and possibly beyond)?
  This happens exactly when every intermediate building $k$ with $m < k < n$
  has its top $(k, H[k])$ on or below the line joining $(m, H[m])$ and $(n, H[n])$.
-/
@[category API, AMS 11]
def is_visible (H : List ℕ) (m : ℕ) (n : ℕ)
(m_le_n : m < n := by omega) (Hl : H.length > n := by omega): Bool := decide (
  ∀ k (hk : k ∈ (Finset.Ioo m n)),
  have k_bound : m < k ∧ k < n := (Finset.mem_Ioo.1 hk)
  let p₀ := (m, H[m])
  let p  := (k, H[k])
  let p₁ := (n, H[n])
  have : p₀.1 < p.1 := k_bound.1
  have : p.1 < p₁.1 := k_bound.2
  point_on_or_below_line p p₀ p₁
)

/--
  Given a list of building heights for all points $0 ≤ k ≤ n$ (and possibly beyond),
  count how many buildings $k$ with $0 ≤ k < n$ can be seen from building $n$.
-/
@[category API, AMS 11]
def num_visible (H : List ℕ) (n : ℕ) (Hl : H.length > n := by simp): ℕ :=
  let k_set : Finset {x // x ∈ Finset.Ico 0 n} := (Finset.Ico 0 n).attach
  let k_is_visible : Finset.Ico 0 n → Prop := fun ⟨k, hk⟩ =>
    have : k < n := (Finset.mem_Ico.mp hk).2
    is_visible H k n
  (k_set.filter k_is_visible).card

/--
  Given a list of building heights and the height $h$ of the next building,
  count how many buildings can be seen from the next building.
-/
@[category API, AMS 11]
def num_visible_next (H : List ℕ) (h : ℕ): ℕ :=
  num_visible (H.concat h) H.length

/--
  Let $n = H.length$. The set of pairs $(h, k)$ for heights $0 ≤ h ≤ n$, where
  $k$ is the number of previous buildings $n$ could see if it has height $h$.
  Note building $n$ can see at most $n$ buildings.
-/
@[category API, AMS 11]
def num_visible_by_height (H : List ℕ) :=
  (Finset.Icc 0 H.length).map ⟨
    fun h => (h, num_visible_next H h),
    fun a b h => by injection h
  ⟩

/--
  The primary defining sequence `a`. Note we define it with the placeholder value of $0$ for now,
  in case the next term does not exist. The sequence does indeed continue forever, i.e.
  $a(0) = 0 → n = 0$, as we will prove later.
-/
def a : ℕ -> ℕ
  | 0 => 0
  | n =>
    /- list of previous heights -/
    let H := (List.finRange n).map (fun (k : Fin n) => a k)
    /- $a(n)$ is the minimum $h$ such that $h = num_visible_next H h$ by definition. -/
    let num_visible_eq_height := (num_visible_by_height H).filter (fun (h, k) => h = k)
    /- It is not clear a priori that there are any such values $h$. -/
    if h' : num_visible_eq_height.Nonempty
      then (num_visible_eq_height.inf' h' fun (k, _) => k)
      else 0

-- Here are some facts about the sequence

/-- Making a building taller cannot decrease the number of buildings it can see. -/
@[category API, AMS 11]
theorem num_visible_next_mono (H : List ℕ) :
Monotone fun h => num_visible_next H h := by
  intro h₀ h₁ hlt
  show num_visible_next H h₀ ≤ num_visible_next H h₁
  simp only [num_visible_next, num_visible, List.concat_eq_append]
  apply Finset.card_le_card

  /- We wish to show building `x` is visible from height `h₁` when it is visible from height `h₀` -/
  intro x
  simp [Finset.mem_filter, Finset.mem_attach, true_and]
  unfold is_visible point_on_or_below_line
  simp only [Finset.mem_Ioo, Std.le_refl, List.getElem_append_right, tsub_self,
    List.getElem_cons_zero, decide_eq_true_eq, forall_and_index, Lean.Elab.WF.paramLet]
  intro hvis k hxk hkH
  have H_concat_len : ∀ h : ℕ, (H ++ [h]).length > k + 1 := by
    intros
    rw [<- List.concat_eq_append, List.length_concat]
    omega
  have len_h₀ : (H ++ [h₀]).length > k + 1 := H_concat_len h₀
  have len_h₁ : (H ++ [h₁]).length > k + 1 := H_concat_len h₁

  /- All we must show is the following inequality.
  Satisying this inequality for all `k` is what it means for the building of height `h₁`
  at position `n` to see the building at position `x`. -/
  show ((H.length : ℤ) - k) * ((H ++ [h₁])[k] - (H ++ [h₁])[x.val]) ≤
    (k - x) * (h₁ - (H ++ [h₁])[k])

  /-  We have the corresponding inequality for `h₀`. -/
  have ineq_h₀ : ((H.length : ℤ) - k) * ((H ++ [h₀])[k] - (H ++ [h₀])[x.val]) ≤
    (k - x) * (h₀ - (H ++ [h₀])[k]) := hvis k hxk hkH

  /- The lists `(H ++ [h₀])` and `(H ++ [h₁])` are equal at all indices `≤ k`. -/
  have eq_at : ∀ m : ℕ, (mlt : m ≤ k) → (H ++ [h₀])[m] = (H ++ [h₁])[m] := by
    intro m mlt
    repeat rw [List.getElem_append_left (lt_of_le_of_lt mlt hkH)]

  rw [<- eq_at k (by omega), <- eq_at x (by omega)]
  apply le_trans ineq_h₀
  gcongr
  omega



@[category API, AMS 11]
def prev_a_list (n : ℕ) := (List.finRange n).map (fun (k : Fin n) => a k)

@[category API, AMS 11]
lemma prev_a_list_length (n : ℕ) : (prev_a_list n).length = n := by
  unfold prev_a_list
  rw [List.length_map, List.length_finRange]

@[category API, AMS 11]
lemma prev_nonempty_pos {n : ℕ} (npos : n > 0 := by omega) : prev_a_list n ≠ [] := by
  rw [← prev_a_list_length n] at npos
  exact List.ne_nil_of_length_pos npos

@[category API, AMS 11]
lemma prev_is_visible (H : List ℕ) (n : ℕ) (npos : n > 0) (Hl : H.length > n := by simp) :
  is_visible H (n-1) n := by
    unfold is_visible
    rw [Bool.decide_iff]
    intro k hk
    simp at hk
    omega

@[category API, AMS 11]
lemma num_visible_next_bounded (H : List ℕ) :
  ∀ h : ℕ, num_visible_next H h ≤ H.length := by
    intro h
    simp only [num_visible_next, num_visible, List.concat_eq_append]
    apply (Finset.card_filter_le _ _).trans
    simp only [Finset.card_attach, Nat.Ico_zero_eq_range, Finset.card_range, Std.le_refl]

@[category API, AMS 11]
lemma num_visible_zero_iff (H : List ℕ) (n : ℕ) (Hl : H.length > n := by simp) :
  (num_visible H n Hl) = 0 ↔ n = 0 := by
  constructor
  · unfold num_visible
    simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_attach, Bool.not_eq_true,
      forall_const, Subtype.forall, Nat.Ico_zero_eq_range, Finset.mem_range]
    intro hn
    by_contra
    have npos : n > 0 := by omega
    /- We should always be able to see the building directly before us. -/
    specialize hn (n-1) (by omega)
    let htrue := prev_is_visible H n npos Hl
    rw [hn] at htrue
    contradiction
  · intro hn
    unfold num_visible
    simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_attach, Bool.not_eq_true,
      forall_const, Subtype.forall, Nat.Ico_zero_eq_range, Finset.mem_range]
    intro a b
    omega -- No buildings precede building 0.

@[category API, AMS 11]
lemma num_visible_next_nonzero (H : List ℕ) (hH : H ≠ []):
  ∀ h : ℕ, num_visible_next H h ≠ 0 := by
    intro h
    unfold num_visible_next
    intro hyp
    rw [num_visible_zero_iff (H.concat h) H.length] at hyp
    apply hH
    exact List.eq_nil_iff_length_eq_zero.2 hyp

/--
  The sequence does indeed go on forever, so the placeholder value of 0 is never used.
-/
@[category API, AMS 11]
theorem a_zero_iff (n : ℕ) : a n = 0 ↔ n = 0 := by
  constructor
  · intros
    by_contra hn_nonzero
    /- `H` is the list of all `a(k)` for `k < n` -/
    let H := prev_a_list n
    have H_length : H.length = n := by exact prev_a_list_length n
    have : H.length > 0 := by omega
    have hH : H ≠ [] := by exact List.ne_nil_of_length_pos this

    /- `v(h)` is the number of buildings visible from height `h` at position `n` -/
    let v := fun h => (num_visible_next H h)
    have v_n_bounded : v n ≤ n := by
      rw [<- H_length]
      exact num_visible_next_bounded H H.length
    let range_0_n := Finset.Icc 0 n

    /- fil is the set of heights such that `v(h) ≤ h` -/
    let fil := range_0_n.filter fun h => v h ≤ h
    have fil_nonempty : fil.Nonempty := by
      use n
      apply Finset.mem_filter.2
      constructor
      · apply Finset.mem_Icc.2
        omega
      · exact v_n_bounded

    /- `h` is the smallest height such that `v(h) ≤ h` -/
    let h := fil.min' fil_nonempty
    have h_nonzero : h ≠ 0 := by
      intro h0
      have : 0 ∈ fil := by rw [<- h0]; apply Finset.min'_mem
      have : v 0 ≤ 0 := (Finset.mem_filter.1 this).2
      have : (v 0 ≠ 0) := num_visible_next_nonzero H hH 0
      omega

    /- `n` satisfies the same property `v(n) ≤ n`, therefore `h ≤ n` -/
    have h_le_n : h ≤ n := by
      have : h ∈ fil := by apply Finset.min'_mem
      have : h ∈ range_0_n := by exact Finset.mem_of_mem_filter h this
      have : h ≤ n := by exact (Finset.mem_Icc.1 this).2
      omega

    /- We show that `h ≤ v(h - 1) ≤ v(h) ≤ h` hence `v(h) = h` -/
    have vhh : v h = h := by
      have vh1_gte : v (h - 1) ≥ h := by
        by_contra hyp
        push Not at hyp
        have h1_fil: (h - 1) ∈ fil := by
          apply Finset.mem_filter.2
          constructor
          · apply Finset.mem_Icc.2
            constructor <;> omega
          · omega
        have : h ≤ h - 1 := by
          apply Finset.min'_le
          exact h1_fil
        omega
      apply le_antisymm
      · have : h ∈ fil := by apply Finset.min'_mem
        exact (Finset.mem_filter.1 this).2
      · apply le_trans vh1_gte
        apply num_visible_next_mono
        omega

    /- This height `h` satisfies the defining property of `a(n)` -/
    have : a n = v h := by
      simp only [a, v, num_visible_by_height, List.length_map, List.length_finRange]
      rw [dif_pos]
      · simp only [Finset.filter_map, Finset.inf'_map]
        /- We show the smallest `0 ≤ k ≤ n` satisfying `k = v(k)` is equal to `v(h)` -/
        show ({k ∈ Finset.Icc 0 n | k = v k}.inf' _ id) = v h
        simp only [v]
        rw [<- Finset.min'_eq_inf']
        /- `v` is defined in terms of min' so this form is more convenient for us -/
        show ({k ∈ Finset.Icc 0 n | k = v k}.min' _) = num_visible_next H h
        have hyp_h : h = num_visible_next H h := by nth_rw 1 [<- vhh]

        /- We have everything we need to show the minimum such `k` must be `h = v(h)` -/
        apply le_antisymm
        · apply Finset.min'_le
          rw [<- hyp_h]
          simp only [Finset.mem_filter, Finset.mem_Icc, zero_le, true_and]
          constructor <;> omega
        · apply Finset.le_min'
          intro l
          simp only [Finset.mem_filter, Finset.mem_Icc, zero_le, true_and]
          intro ⟨hln, hvll⟩
          rw [<- hyp_h]
          simp only [h, fil, range_0_n]
          apply Finset.min'_le
          simp only [Finset.mem_filter, Finset.mem_Icc, zero_le, true_and]
          exact ⟨hln, le_of_eq hvll.symm⟩
      · /- We must show that this set is nonempty,
        which is easy since we have already shown it contains `h`. -/
        simp only [Finset.filter_map, Finset.map_nonempty]
        show ({k ∈ Finset.Icc 0 n | k = v k}).Nonempty
        use h
        simp only [Finset.mem_filter, Finset.mem_Icc, zero_le, true_and]
        exact ⟨h_le_n, vhh.symm⟩

    /- We have now shown that `0 = a(n) = v(h) = h ≠ 0` -/
    apply h_nonzero
    omega
  · show n = 0 → a n = 0
    intro rfl; simp only [a]

@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by simp only [a]

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by native_decide

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by native_decide

@[category test, AMS 11]
theorem a_3 : a 3 = 2 := by native_decide

@[category test, AMS 11]
theorem a_14 : a 14 = 1 := by native_decide

@[category test, AMS 11]
theorem a_15 : a 15 = 10 := by native_decide

@[category test, AMS 11]
theorem a_16 : a 16 = 1 := by native_decide


/--
Conjecture: $\limsup_{n → ∞} (\sum_{k=1..n} a(k))/n ≤ 3$
$a(n)$ is the backward degree of node n in the natural visibility graph of the sequence itself
(Lacasa et al., 2008), with collinear points counted as visible: each new term is the least
value equal to the number of earlier terms it is connected to.
Consequently, $\sum_{k=1..n} a(k)$ is the number of edges of the natural visibility graph of the
first $n$ terms, and the conjecture... is equivalent to the asymptotic mean degree of this
graph being at most $6$. - Francisco J. Muñoz, Oct 26 2026
-/
@[category research open, AMS 11]
theorem conjecture :
  let f := (fun n : ℕ => (∑ k ∈ Finset.range n, a k : ℝ) / (n : ℝ))
  Filter.IsBoundedUnder (· ≤ ·) Filter.atTop f
  ∧ Filter.limsup f Filter.atTop ≤ (3 : ℝ) := by
    sorry

end OeisA400000
