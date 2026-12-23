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
# The Bodirsky–Pinsker conjecture

The Bodirsky–Pinsker conjecture says that if $\mathbb{C}$ is a first-order reduct of a finitely
bounded homogeneous structure in a finite relational language, then $\operatorname{CSP}(\mathbb{C})$
is either in $\mathrm{P}$ or $\mathrm{NP}$-complete. A structure is homogeneous if every
isomorphism between finite substructures extends to an automorphism. It is finitely bounded if
its finite substructures are exactly those that embed none of finitely many finite obstructions.
A first-order reduct is a structure on the same domain whose relations are first-order definable
in the ambient structure. The constraint satisfaction problem asks whether a finite structure of
the same signature admits a homomorphism into the template.

The conjecture has been confirmed for first-order reducts of $(\mathbb{Q},<)$, of homogeneous
graphs, of the random poset, and of several other classes. Feller and Pinsker, LICS 2026, and
Dorochko and Wrona, arXiv:2601.22691, both record that the general conjecture remains open.
Dorochko and Wrona prove a coarser dichotomy, between first-order definability and
$\mathrm{L}$-hardness, for first-order expansions of finitely bounded homogeneous model-complete
cores.

*References:*
- [BP] M. Bodirsky and M. Pinsker, *Schaefer's theorem for graphs*, STOC 2011, and later
  formulations of the dichotomy conjecture for finitely bounded homogeneous structures.
- [FP26] R. Feller and M. Pinsker, *Decidability of interpretability*, LICS 2026.
  arXiv:2602.02302.
- [DW26] L. Dorochko and M. Wrona, *Constraint satisfaction problems over finitely bounded
  homogeneous structures: a dichotomy between FO and L-hard*, 2026. arXiv:2601.22691.
-/

@[expose] public section

namespace BodirskyPinskerConjecture

open FirstOrder FirstOrder.Language ComplexityTheory

/-- A finite relational signature. -/
structure FiniteRelSignature where
  /-- The relation symbols. -/
  Sym : Type
  /-- The signature is finite. -/
  [symFintype : Fintype Sym]
  /-- Equality of symbols is decidable. -/
  [symDecEq : DecidableEq Sym]
  /-- The arity of each symbol. -/
  arity : Sym → ℕ

attribute [instance] FiniteRelSignature.symFintype FiniteRelSignature.symDecEq

/-- The first-order language of a finite relational signature. -/
def FiniteRelSignature.language (σ : FiniteRelSignature) : Language where
  Functions := fun _ => Empty
  Relations := fun n => { s : σ.Sym // σ.arity s = n }

/-- A relational structure interprets each symbol by a relation of the corresponding arity. -/
abbrev RelStructure (σ : FiniteRelSignature) (α : Type*) :=
  (s : σ.Sym) → (Fin (σ.arity s) → α) → Prop

/-- Interpret a relational structure as a first-order structure. -/
@[instance_reducible]
def toStructure {σ : FiniteRelSignature} {α : Type*} (B : RelStructure σ α) :
    σ.language.Structure α where
  funMap := fun f => Empty.elim f
  RelMap := fun {_} r v => B r.1 fun i => v (Fin.cast r.2 i)

/-- A finite relational structure on the domain `Fin n`. -/
structure FinInstance (σ : FiniteRelSignature) where
  /-- The size of the domain. -/
  n : ℕ
  /-- The interpretation of each relation symbol. -/
  rel : (s : σ.Sym) → (Fin (σ.arity s) → Fin n) → Bool

/-- A homomorphism from a finite instance into a relational structure. -/
def HomTo {σ : FiniteRelSignature} {α : Type*} (X : FinInstance σ) (C : RelStructure σ α) :
    Prop :=
  ∃ f : Fin X.n → α, ∀ (s : σ.Sym) (t : Fin (σ.arity s) → Fin X.n),
    X.rel s t = true → C s (f ∘ t)

/-- An induced embedding of one finite instance into another. -/
def Embeds {σ : FiniteRelSignature} (X Y : FinInstance σ) : Prop :=
  ∃ f : Fin X.n → Fin Y.n, Function.Injective f ∧
    ∀ (s : σ.Sym) (t : Fin (σ.arity s) → Fin X.n),
      X.rel s t = true ↔ Y.rel s (f ∘ t) = true

/-- The finite instance `X` belongs to the age of `B`. -/
def AgeContains {σ : FiniteRelSignature} {α : Type*} (B : RelStructure σ α)
    (X : FinInstance σ) : Prop :=
  ∃ f : Fin X.n → α, Function.Injective f ∧
    ∀ (s : σ.Sym) (t : Fin (σ.arity s) → Fin X.n),
      X.rel s t = true ↔ B s (f ∘ t)

/--
A structure is homogeneous if every isomorphism between finite induced substructures extends
to an automorphism.
-/
def IsHomogeneous {σ : FiniteRelSignature} {α : Type*} (B : RelStructure σ α) : Prop :=
  ∀ (n : ℕ) (a b : Fin n → α),
    (∀ i j, a i = a j ↔ b i = b j) →
    (∀ (s : σ.Sym) (t : Fin (σ.arity s) → Fin n), B s (a ∘ t) ↔ B s (b ∘ t)) →
    ∃ e : α ≃ α, (∀ (s : σ.Sym) (v : Fin (σ.arity s) → α), B s v ↔ B s (e ∘ v)) ∧
      ∀ i, e (a i) = b i

/--
A structure is finitely bounded if its age is the class of finite structures that embed none
of finitely many finite obstructions.
-/
def IsFinitelyBounded {σ : FiniteRelSignature} {α : Type*} (B : RelStructure σ α) : Prop :=
  ∃ (k : ℕ) (F : Fin k → FinInstance σ),
    ∀ X : FinInstance σ, AgeContains B X ↔ ∀ i, ¬ Embeds (F i) X

/--
`C` is a first-order reduct of `B` if every relation of `C` is defined by a first-order
formula in the language of `B`.
-/
def IsFOReduct {σ τ : FiniteRelSignature} {α : Type*}
    (B : RelStructure σ α) (C : RelStructure τ α) : Prop :=
  letI := toStructure B
  ∀ s : τ.Sym, ∃ φ : σ.language.Formula (Fin (τ.arity s)),
    ∀ v : Fin (τ.arity s) → α, C s v ↔ φ.Realize v

/-- The `i`-th coordinate of the tuple with index `k`, in base `n`. -/
def tupleCoord (n a : ℕ) (k : Fin (n ^ a)) (i : Fin a) : Fin n :=
  if h : n = 0 then
    Fin.elim0 (Fin.cast (by simp [h, Nat.ne_of_gt i.pos]) k)
  else
    ⟨(k.1 / n ^ i.1) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero h)⟩

/-- All tuples of length `a` over `Fin n`, in index order. -/
def allTuples (n a : ℕ) : List (Fin a → Fin n) :=
  (List.finRange (n ^ a)).map fun k i => tupleCoord n a k i

/-- Read a unary natural number: a block of `true` bits ended by `false`. -/
def readUnary : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (readUnary rest).map fun p => (p.1 + 1, p.2)

/-- Read exactly `m` bits. -/
def readBits : ℕ → List Bool → Option (List Bool × List Bool)
  | 0, xs => some ([], xs)
  | _ + 1, [] => none
  | m + 1, b :: xs => (readBits m xs).map fun p => (b :: p.1, p.2)

/-- Read the truth table of one relation of arity `a` on a domain of size `n`. -/
def readRelation (n a : ℕ) (bits : List Bool) :
    Option ((Fin a → Fin n) → Bool) × List Bool :=
  match readBits (n ^ a) bits with
  | none => (none, bits)
  | some (vals, rest) =>
    (some fun t =>
      vals.getD (∑ i : Fin a, (t i).1 * n ^ i.1) false, rest)

/-- Read the relations of every symbol, in the order of `Finset.univ`. -/
def readRelations (σ : FiniteRelSignature) (n : ℕ) :
    List σ.Sym → List Bool → Option ((s : σ.Sym) → (Fin (σ.arity s) → Fin n) → Bool) × List Bool
  | [], bits => (some fun _ _ => false, bits)
  | s :: ss, bits =>
    match readRelation n (σ.arity s) bits with
    | (none, _) => (none, bits)
    | (some table, rest) =>
      match readRelations σ n ss rest with
      | (none, _) => (none, bits)
      | (some tables, rest') =>
        (some fun s' t => if h : s' = s then table (h ▸ t) else tables s' t, rest')

/-- Decode a bitstring as a finite instance, rejecting malformed strings. -/
noncomputable def decodeInstance (σ : FiniteRelSignature) (bits : List Bool) :
    Option (FinInstance σ) :=
  match readUnary bits with
  | none => none
  | some (n, rest) =>
    match readRelations σ n (Finset.univ : Finset σ.Sym).toList rest with
    | (none, _) => none
    | (some rel, []) => some ⟨n, rel⟩
    | (some _, _ :: _) => none

/-- Encode a finite instance as a bitstring. -/
noncomputable def encodeInstance {σ : FiniteRelSignature} (X : FinInstance σ) : List Bool :=
  List.replicate X.n true ++ false ::
    (Finset.univ : Finset σ.Sym).toList.flatMap fun s =>
      (allTuples X.n (σ.arity s)).map fun t => X.rel s t

/--
The decision problem $\operatorname{CSP}(C)$: a bitstring is accepted when it encodes a finite
instance that admits a homomorphism into $C$.
-/
noncomputable def cspDecision {σ : FiniteRelSignature} {α : Type*}
    (C : RelStructure σ α) : DecisionProblem :=
  open scoped Classical in
  fun bits =>
    match decodeInstance σ bits with
    | none => false
    | some X => if HomTo X C then true else false

/-- $\operatorname{CSP}(C)$ is solvable in polynomial time. -/
def InP_CSP {σ : FiniteRelSignature} {α : Type*} (C : RelStructure σ α) : Prop :=
  cspDecision C ∈ P

/-- `A` many-one reduces to `B` in polynomial time. -/
def ManyOneReducible (A B : DecisionProblem) : Prop :=
  ∃ f : List Bool → List Bool, IsPolyTime f ∧ ∀ x, A x = B (f x)

/-- `L` is NP-complete under polynomial-time many-one reductions. -/
def IsNPComplete (L : DecisionProblem) : Prop :=
  L ∈ NP ∧ ∀ L' ∈ NP, ManyOneReducible L' L

/-- $\operatorname{CSP}(C)$ is NP-complete. -/
def NPComplete_CSP {σ : FiniteRelSignature} {α : Type*} (C : RelStructure σ α) : Prop :=
  IsNPComplete (cspDecision C)

/-- The empty finite instance admits a homomorphism into every structure. -/
@[category test, AMS 3 68]
theorem homTo_empty {σ : FiniteRelSignature} {α : Type*} (C : RelStructure σ α) :
    HomTo ⟨0, fun _ _ => false⟩ C :=
  ⟨fun i => Fin.elim0 i, fun _ _ ht => by cases ht⟩

/-- Every relational structure is a first-order reduct of itself. -/
@[category test, AMS 3 68]
theorem isFOReduct_self {σ : FiniteRelSignature} {α : Type*} (B : RelStructure σ α) :
    IsFOReduct B B := by
  intro s
  let R : σ.language.Relations (σ.arity s) := ⟨s, rfl⟩
  let φ : σ.language.Formula (Fin (σ.arity s)) :=
    BoundedFormula.rel R fun i => Term.var (Sum.inl i)
  refine ⟨φ, fun v => ?_⟩
  let _ := toStructure B
  change B s v ↔ Structure.RelMap R (fun i => (Term.var (Sum.inl i)).realize (Sum.elim v default))
  rfl

/-- Every decision problem many-one reduces to itself. -/
@[category test, AMS 3 68]
theorem manyOneReducible_refl (A : DecisionProblem) : ManyOneReducible A A :=
  ⟨id, isPolyTime_id, fun _ => rfl⟩

/-- Reading a unary zero consumes the leading `false` bit. -/
@[category test, AMS 3 68]
theorem readUnary_false (rest : List Bool) : readUnary (false :: rest) = some (0, rest) :=
  rfl

/-- A malformed empty bitstring does not decode as a finite instance. -/
@[category test, AMS 3 68]
theorem decodeInstance_nil (σ : FiniteRelSignature) : decodeInstance σ [] = none := by
  simp [decodeInstance, readUnary]

/--
The Bodirsky–Pinsker conjecture. If $C$ is a first-order reduct of a finitely bounded
homogeneous structure in a finite relational language, then $\operatorname{CSP}(C)$ is in
$\mathrm{P}$ or $\mathrm{NP}$-complete.
-/
@[category research open, AMS 3 68]
theorem bodirsky_pinsker_conjecture
    {σ τ : FiniteRelSignature} {α : Type} [Countable α]
    (B : RelStructure σ α) (C : RelStructure τ α)
    (_hhom : IsHomogeneous B) (_hfb : IsFinitelyBounded B) (_hred : IsFOReduct B C) :
    InP_CSP C ∨ NPComplete_CSP C := by
  sorry

end BodirskyPinskerConjecture
