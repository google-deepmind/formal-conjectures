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
import Std

/-! Entry 775. The common-suffix argument for visibly pushdown group languages.
The presentation is standalone. Finite carriers are given by exhaustive lists. -/
namespace Residuals
universe u v w g
abbrev Word (A : Type u) := List A
abbrev Lang (A : Type u) := Word A → Prop
variable {A : Type u} {Q : Type v} {B : Type w}

def after (L : Lang A) (u : Word A) : Lang A := fun v => L (u ++ v)

def Recognized (L : Lang A) : Prop :=
  ∃ (S : Type u) (states : List S) (start : S) (step : S → A → S) (accept : S → Prop),
    (∀ s, s ∈ states) ∧ ∀ u, L u ↔ accept (u.foldl step start)

theorem dfa (L : Lang A) (xs : List (Word A))
    (cover : ∀ u, ∃ v ∈ xs, after L u = after L v) : Recognized L := by
  let S := {P : Lang A // ∃ u, P = after L u}
  let state : Word A → S := fun u => ⟨after L u, u, rfl⟩
  let step : S → A → S := fun s a =>
    ⟨fun v => s.val (a::v), by
      obtain ⟨u,hu⟩ := s.property
      exact ⟨u ++ [a], by funext v; simp [hu, after]⟩⟩
  refine ⟨S, xs.map state, state [], step, fun s => s.val [], ?_, ?_⟩
  · intro s
    obtain ⟨u,hu⟩ := s.property
    obtain ⟨v,hv,he⟩ := cover u
    exact List.mem_map.mpr ⟨v,hv,Subtype.ext (hu.trans he).symm⟩
  · have aux : ∀ u v, (v : Word A).foldl step (state u) = state (u ++ v) := by
      intro u v
      induction v generalizing u with
      | nil => simp
      | cons a t ih =>
        have h : step (state u) a = state (u ++ [a]) := by
          apply Subtype.ext
          funext z
          simp [step,state,after]
        rw [List.foldl_cons, h, ih]
        simp
    intro u
    rw [aux]
    simp [state, after]

theorem bound {X : Type u} (xs ys : List X) (nd : xs.Nodup)
    (sub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
    have h := sub x (by simp)
    have hpos := List.length_pos_of_mem h
    have k := ih (ys.erase x) ht (by
      intro y hy
      have ne : y ≠ x := fun he => hn (he ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (sub y (by simp [hy])))
    rw [List.length_erase_of_mem h] at k
    simp only [List.length_cons]
    omega

/-- Finite batches may use different codes, provided the same finite codebook works. -/
theorem finite_batches (L : Lang A) (book : List (Lang A))
    (code : ∀ xs : List (Word A), ∃ f : Word A → Lang A,
      (∀ u ∈ xs, f u ∈ book) ∧ (∀ u v, f u = f v → after L u = after L v)) :
    Recognized L := by
  classical
  apply Classical.byContradiction
  intro bad
  have grow : ∀ n : Nat, ∃ xs : List (Word A), xs.length = n ∧ (xs.map (after L)).Nodup := by
    intro n
    induction n with
    | zero => exact ⟨[],rfl,by simp⟩
    | succ n ih =>
      obtain ⟨xs,he,hnd⟩ := ih
      have fresh : ∃ u, after L u ∉ xs.map (after L) := by
        apply Classical.byContradiction
        intro h
        apply bad
        apply dfa L xs
        intro u
        have m : after L u ∈ xs.map (after L) :=
          Classical.byContradiction (fun hh => h ⟨u,hh⟩)
        obtain ⟨v,hv,e⟩ := List.mem_map.mp m
        exact ⟨v,hv,e.symm⟩
      obtain ⟨u,hu⟩ := fresh
      exact ⟨u::xs,by simp [he],by rw [List.map_cons,List.nodup_cons]; exact ⟨hu,hnd⟩⟩
  obtain ⟨xs,hlen,nd⟩ := grow (book.length + 1)
  obtain ⟨f,sub,inj⟩ := code xs
  have nd' : (xs.map f).Nodup := by
    apply List.pairwise_map.mpr
    exact (List.pairwise_map.mp nd).imp (fun {x y} h e => h (inj x y e))
  have small := bound _ book nd' (by
    intro x h
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    exact sub u hu)
  rw [List.length_map] at small
  omega

inductive Role | call | internal | ret
structure Machine (A : Type u) (Q : Type v) (B : Type w) where
  kind : A → Role
  start : Q → Prop
  accept : Q → Prop
  call : Q → A → Q → B → Prop
  int : Q → A → Q → Prop
  ret : Q → A → Option B → Q → Prop

abbrev Config (Q : Type v) (B : Type w) := Q → List B → Prop
namespace Machine
variable (M : Machine A Q B)
def initial (P : Q → Prop) : Config Q B := fun q t => P q ∧ t = []
def advance (C : Config Q B) (a : A) : Config Q B := fun q t =>
  ∃ p s, C p s ∧ match M.kind a with
    | .call => ∃ b, M.call p a q b ∧ t = b :: s
    | .internal => M.int p a q ∧ t = s
    | .ret => M.ret p a s.head? q ∧ t = s.tail
def run (C : Config Q B) (u : Word A) : Config Q B := u.foldl M.advance C
def cont (C : Config Q B) : Lang A := fun w => ∃ q s, M.run C w q s ∧ M.accept q
def L : Lang A := M.cont (initial M.start)
def proj (C : Config Q B) (q : Q) : Prop := ∃ s, C q s

theorem app (C : Config Q B) (u v : Word A) :
    M.run C (u ++ v) = M.run (M.run C u) v := by
  simp only [run, List.foldl_append]
theorem residual (u : Word A) :
    after M.L u = M.cont (M.run (initial M.start) u) := by
  funext v
  simp only [L,after,cont,app]

def bounded (C : Config Q B) (n : Nat) := ∀ p s, C p s → s.length ≤ n

theorem one (C : Config Q B) (a : A) {n : Nat} (h : bounded C n) :
    bounded (M.advance C a) (n+1) := by
  rintro q t ⟨p,s,hs,w⟩
  have hlen := h p s hs
  cases k : M.kind a <;> rw [k] at w
  · obtain ⟨b,_,rfl⟩ := w
    simp; omega
  · obtain ⟨_,rfl⟩ := w
    omega
  · obtain ⟨_,rfl⟩ := w
    simp; omega

theorem height (u : Word A) {n : Nat} (C : Config Q B) (h : bounded C n) :
    bounded (M.run C u) (n+u.length) := by
  induction u generalizing n C with
  | nil => exact h
  | cons a u ih =>
    have k := ih (M.advance C a) (M.one C a h)
    rw [show n+(a::u).length=n+1+u.length by simp; omega]
    exact k

theorem reset (a : A) (hr : M.kind a = .ret) (n : Nat) (C : Config Q B)
    (h : bounded C n) : bounded (M.run C (List.replicate n a)) 0 := by
  induction n generalizing C with
  | zero => exact h
  | succ n ih =>
    rw [List.replicate_succ]
    apply ih (M.advance C a)
    rintro q t ⟨p,s,hs,w⟩
    rw [hr] at w
    obtain ⟨_,rfl⟩ := w
    have := h p s hs
    simp; omega

theorem move (nor : ∀ a, M.kind a ≠ .ret) {C D : Config Q B}
    (h : proj C = proj D) (a : A) (q : Q) :
    proj (M.advance C a) q → proj (M.advance D a) q := by
  rintro ⟨t,p,s,hs,w⟩
  obtain ⟨v,hv⟩ := (show proj D p from h ▸ (show proj C p from ⟨s,hs⟩))
  cases k : M.kind a <;> rw [k] at w
  · obtain ⟨b,hb,_⟩ := w
    exact ⟨b::v,p,v,hv,by rw [k]; exact ⟨b,hb,rfl⟩⟩
  · exact ⟨v,p,v,hv,by rw [k]; exact ⟨w.1,rfl⟩⟩
  · exact (nor a k).elim

theorem blind (nor : ∀ a, M.kind a ≠ .ret) {C D : Config Q B}
    (h : proj C = proj D) : M.cont C = M.cont D := by
  funext w
  have eq : proj (M.run C w) = proj (M.run D w) := by
    induction w generalizing C D with
    | nil => exact h
    | cons a w ih =>
      apply ih (C := M.advance C a) (D := M.advance D a)
      funext q
      exact propext ⟨M.move nor h a q, M.move nor h.symm a q⟩
  have e : ∀ (T : Config Q B), M.cont T w ↔ ∃ q, proj (M.run T w) q ∧ M.accept q := by
    intro T
    exact ⟨fun ⟨q,s,hs,hq⟩ => ⟨q,⟨s,hs⟩,hq⟩,fun ⟨q,⟨s,hs⟩,hq⟩ => ⟨q,s,hs,hq⟩⟩
  exact propext ((e C).trans (by rw [eq]; exact (e D).symm))
/-- A list of all sublists, sufficient to encode all sets of controls. -/
def choices : List Q → List (List Q)
  | [] => [[]]
  | q::qs => choices qs ++ (choices qs).map (q :: ·)

theorem choices_size (qs : List Q) : (choices qs).length = 2 ^ qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [choices,List.length_append,List.length_map,List.length_cons,ih,Nat.pow_succ]
    omega

theorem represent (qs : List Q) (P : Q → Prop) :
    ∃ ys ∈ choices qs, ∀ q, q ∈ ys ↔ q ∈ qs ∧ P q := by
  classical
  induction qs with
  | nil => exact ⟨[],by simp [choices],by simp⟩
  | cons q qs ih =>
    obtain ⟨ys,hy,e⟩ := ih
    by_cases h : P q
    · refine ⟨q::ys,List.mem_append.mpr (.inr (List.mem_map.mpr ⟨ys,hy,rfl⟩)),?_⟩
      intro x
      by_cases hx : x=q
      · simp [hx,h]
      · simp [hx,e]
    · refine ⟨ys,List.mem_append.mpr (.inl hy),?_⟩
      intro x
      by_cases hx : x=q
      · simp [hx,e,h]
      · simp [hx,e]

def book (qs : List Q) : List (Lang A) :=
  (choices qs).map fun ys => M.cont (initial (fun q => q ∈ ys))

theorem in_book (qs : List Q) (hq : ∀ q, q ∈ qs) (C : Config Q B)
    (hc : M.cont C = M.cont (initial (proj C))) : M.cont C ∈ M.book qs := by
  obtain ⟨ys,hys,e⟩ := represent qs (proj C)
  have he : (fun q => q ∈ ys) = proj C := by
    funext q
    exact propext ((e q).trans ⟨fun h => h.2,fun h => ⟨hq q,h⟩⟩)
  apply List.mem_map.mpr
  refine ⟨ys,hys,?_⟩
  change M.cont (initial (fun q => q ∈ ys)) = M.cont C
  rw [he,hc]

theorem empty_form (C : Config Q B) (h : bounded C 0) : C = initial (proj C) := by
  have he : ∀ q s, C q s → s = [] := by
    intro q s hs
    have := h q s hs
    cases s with
    | nil => rfl
    | cons a t => simp at this
  funext q s
  apply propext
  constructor
  · intro hs
    exact ⟨⟨s,hs⟩,he q s hs⟩
  · rintro ⟨⟨t,ht⟩,rfl⟩
    exact he q t ht ▸ ht

theorem regular (qs : List Q) (hq : ∀ q, q ∈ qs)
    (cancel : ∀ a : A, ∃ b : A, ∀ u v : Word A,
       M.L (u ++ a::b::v) ↔ M.L (u ++ v)) : Recognized M.L := by
  apply finite_batches M.L (M.book qs)
  intro xs
  by_cases ret : ∃ a, M.kind a = .ret
  · obtain ⟨a,ha⟩ := ret
    obtain ⟨b,hb⟩ := cancel a
    have inj : ∀ n : Nat, ∀ u v : Word A,
        after M.L (u ++ List.replicate n a) = after M.L (v ++ List.replicate n a) →
        after M.L u = after M.L v := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        intro u v e
        have h : after M.L (u ++ [a]) = after M.L (v ++ [a]) := by
          apply ih
          simpa only [List.append_assoc,List.cons_append,List.nil_append,List.replicate_succ] using e
        funext t
        have he := congrFun h (b::t)
        simp only [after,List.append_assoc,List.cons_append,List.nil_append] at he
        exact propext ((hb u t).symm.trans ((Iff.of_eq he).trans (hb v t)))
    let n := xs.flatten.length
    have mx : ∀ x ∈ xs, x.length ≤ n := by
      unfold n
      clear inj
      induction xs with
      | nil => simp
      | cons y ys ih =>
        intro x hx
        rw [List.flatten_cons,List.length_append]
        rcases List.mem_cons.mp hx with he|hs
        · rw [he]; omega
        · have := ih x hs; omega
    refine ⟨fun u => after M.L (u ++ List.replicate n a),?_,inj n⟩
    intro u hu
    change after M.L (u ++ List.replicate n a) ∈ M.book qs
    rw [M.residual, M.app]
    apply M.in_book qs hq
    apply congrArg M.cont
    apply empty_form
    apply M.reset a ha n
    have ht := M.height u (n:=0) (initial M.start) (by
      rintro q s ⟨_,rfl⟩
      simp)
    intro q s hs
    have := ht q s hs
    have := mx u hu
    omega
  · have nor : ∀ a, M.kind a ≠ .ret := fun a h => ret ⟨a,h⟩
    refine ⟨after M.L,?_,fun _ _ h => h⟩
    intro u _
    rw [M.residual]
    apply M.in_book qs hq
    apply M.blind nor
    funext q
    exact propext ⟨fun h => ⟨[],h,rfl⟩,fun ⟨_,h,_⟩ => h⟩

/-- A group-valued projection sends each letter and its formal inverse to
a pair with product one. Surjectivity and finite stack alphabet are unnecessary. -/
theorem group_preimage {G : Type g} [Mul G] [OfNat G 1]
    (assoc : ∀ x y z : G, (x*y)*z = x*(y*z)) (one_mul : ∀ x : G, 1*x = x)
    (ev : A → G) (inv : A → A) (hi : ∀ a, ev a * ev (inv a) = 1)
    (π : Word A → G) (concat : ∀ u v, π (u++v) = π u * π v)
    (cons : ∀ a v, π (a::v) = ev a * π v)
    (S : G → Prop) (qs : List Q) (hq : ∀ q, q ∈ qs)
    (accepts : ∀ w, M.L w ↔ S (π w)) :
    Recognized (fun w => S (π w)) := by
  have heq : M.L = (fun w => S (π w)) := funext (fun w => propext (accepts w))
  rw [← heq]
  apply M.regular qs hq
  intro a
  refine ⟨inv a,?_⟩
  intro u v
  rw [accepts,accepts,concat,concat,cons,cons,← assoc (ev a),hi,one_mul]

#print axioms group_preimage
/-- The signed alphabet and product convention of Ciobanu and Turaev. -/
def letter {X : Type u} {G : Type v} (val : X → G) (inverse : G → G)
    (a : X × Bool) : G := if a.2 then val a.1 else inverse (val a.1)

def product {X : Type u} {G : Type v} [Mul G] [OfNat G 1]
    (val : X → G) (inverse : G → G) (w : Word (X × Bool)) :=
  w.foldr (fun a z => letter val inverse a * z) (1 : G)

theorem signed {X : Type u} {G : Type g} [Mul G] [OfNat G 1]
    (assoc : ∀ x y z : G, (x*y)*z = x*(y*z)) (one_mul : ∀ x : G, 1*x = x)
    (val : X → G) (inverse : G → G)
    (right : ∀ x, x * inverse x = 1) (left : ∀ x, inverse x * x = 1)
    (V : Machine (X × Bool) Q B)
    (S : G → Prop) (qs : List Q) (hq : ∀ q, q ∈ qs)
    (accepts : ∀ w, V.L w ↔ S (product val inverse w)) :
    Recognized (fun w => S (product val inverse w)) := by
  apply V.group_preimage assoc one_mul (letter val inverse)
    (fun a => (a.1,!a.2)) _ (product val inverse) _ _ S qs hq accepts
  · intro a
    rcases a with ⟨x,b⟩
    cases b
    · exact left (val x)
    · exact right (val x)
  · intro t w
    induction t with
    | nil => exact (one_mul _).symm
    | cons a t ih =>
      change letter val inverse a * product val inverse (t ++ w) =
        (letter val inverse a * product val inverse t) * product val inverse w
      rw [ih,assoc]
  · intros; rfl

#print axioms signed
end Machine
end Residuals
