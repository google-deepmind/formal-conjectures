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
import FormalConjecturesUtil

/-!
# Tests for StubLinter
-/

set_option linter.style.stubs true
set_option linter.style.namespace false

/--
warning: Placeholder definitions (e.g., `opaque foo : Type*`) are not allowed.

Note: This linter can be disabled with `set_option linter.style.stubs false`
-/
#guard_msgs(warning) in
opaque MyOpaqueType : Type

/--
warning: New axioms (e.g., `axiom foo : ...`) are not allowed.

Note: This linter can be disabled with `set_option linter.style.stubs false`
-/
#guard_msgs(warning) in
axiom MyNewAxiom : 1 = 1

/--
warning: Placeholder definitions (e.g., `def foo : Type := sorry`) are not allowed.

Note: This linter can be disabled with `set_option linter.style.stubs false`
-/
#guard_msgs(warning) in
def MyDefSorry : Nat := sorry

/--
warning: Placeholder definitions (e.g., `def foo : Type := sorry`) are not allowed.

Note: This linter can be disabled with `set_option linter.style.stubs false`
-/
#guard_msgs(warning) in
def MyDefBySorry : Nat := by sorry

/--
warning: Placeholder definitions (e.g., `def foo : Type := sorry`) are not allowed.

Note: This linter can be disabled with `set_option linter.style.stubs false`
-/
#guard_msgs(warning) in
def MyDefByAdmit : Nat := by admit

/--
warning: Placeholder definitions (e.g., `def foo : Type := sorry`) are not allowed.

Note: This linter can be disabled with `set_option linter.style.stubs false`
-/
#guard_msgs(warning) in
def MyDefPattern : Nat → Nat | 0 => sorry | _ => 1

/--
warning: Placeholder definitions (e.g., `def foo : Type := sorry`) are not allowed.

Note: This linter can be disabled with `set_option linter.style.stubs false`
-/
#guard_msgs(warning) in
abbrev MyAbbrevSorry : Nat := sorry

#guard_msgs in
def MyNormalType : Type := Nat

#guard_msgs in
theorem MyTheoremWithSorry : 1 = 1 := by sorry

/--
warning: Placeholder definitions (e.g., `def foo : Type := sorry`) are not allowed.

Note: This linter can be disabled with `set_option linter.style.stubs false`
-/
#guard_msgs(warning) in
def answer : Nat := sorry

-- The unknown of a value question is allowed when paired with a `@[question value]` theorem.
#guard_msgs in
def some_value_question.answer : Nat := sorry

/-- What is the value of `some_value_question.answer`? -/
@[category research open, question value]
theorem some_value_question : some_value_question.answer = 0 := by
  sorry

#guard_msgs in
run_cmd
  StubLinter.stubLinter.run (Lean.mkNode ``Lean.Parser.Command.eoi #[Lean.mkAtom ""])

-- An orphan `.answer` stub without a `@[question value]` theorem should be flagged at end of input.
#guard_msgs in
def orphan.answer : Nat := sorry

/--
warning: Placeholder definitions ending in `.answer` are only allowed for `@[question value]` theorems.

Note: This linter can be disabled with `set_option linter.style.stubs false`
-/
#guard_msgs(warning) in
run_cmd
  StubLinter.stubLinter.run (Lean.mkNode ``Lean.Parser.Command.eoi #[Lean.mkAtom ""])

/-- Pair `orphan.answer` so subsequent end-of-input checks stay clean. -/
@[category research open, question value]
theorem orphan : orphan.answer = 0 := by
  sorry

-- A `.answer` stub whose theorem is not tagged `@[question value]` should also be flagged.
#guard_msgs in
def not_a_question.answer : Nat := sorry

/-- A theorem without `@[question value]` should not exempt `.answer`. -/
@[category research open]
theorem not_a_question : not_a_question.answer = 0 := by
  sorry

/--
warning: Placeholder definitions ending in `.answer` are only allowed for `@[question value]` theorems.

Note: This linter can be disabled with `set_option linter.style.stubs false`
-/
#guard_msgs(warning) in
run_cmd
  StubLinter.stubLinter.run (Lean.mkNode ``Lean.Parser.Command.eoi #[Lean.mkAtom ""])

attribute [question value] not_a_question

-- Disabling the linter on a single declaration suppresses the `.answer` check at end of input.
set_option linter.style.stubs false in
#guard_msgs in
def disabled_stub.answer : Nat := sorry

#guard_msgs in
run_cmd
  StubLinter.stubLinter.run (Lean.mkNode ``Lean.Parser.Command.eoi #[Lean.mkAtom ""])

-- Turning the linter off globally while opting in on a single declaration still reports at end of input.
set_option linter.style.stubs false

#guard_msgs in
set_option linter.style.stubs true in
def scoped_orphan.answer : Nat := by sorry

/--
warning: Placeholder definitions ending in `.answer` are only allowed for `@[question value]` theorems.

Note: This linter can be disabled with `set_option linter.style.stubs false`
-/
#guard_msgs(warning) in
run_cmd
  StubLinter.stubLinter.run (Lean.mkNode ``Lean.Parser.Command.eoi #[Lean.mkAtom ""])

/-- Pair `scoped_orphan.answer` so the file's real end-of-input check stays clean. -/
@[category research open, question value]
theorem scoped_orphan : scoped_orphan.answer = 0 := by
  sorry

-- Scoped opt-in inside a `mutual` block still reports at end of input when the global option is false.
#guard_msgs in
set_option linter.style.stubs true in
mutual
  def mutual_scoped_helper : Nat := 0
  def mutual_scoped_orphan.answer : Nat := by sorry
end

/--
warning: Placeholder definitions ending in `.answer` are only allowed for `@[question value]` theorems.

Note: This linter can be disabled with `set_option linter.style.stubs false`
-/
#guard_msgs(warning) in
run_cmd
  StubLinter.stubLinter.run (Lean.mkNode ``Lean.Parser.Command.eoi #[Lean.mkAtom ""])

/-- Pair `mutual_scoped_orphan.answer` so the file's real end-of-input check stays clean. -/
@[category research open, question value]
theorem mutual_scoped_orphan : mutual_scoped_orphan.answer = 0 := by
  sorry

-- Scoped opt-out inside a `mutual` block suppresses the `.answer` check when the global option is true.
set_option linter.style.stubs true

set_option linter.style.stubs false in
#guard_msgs in
mutual
  def mutual_disabled_helper : Nat := 0
  def mutual_disabled_stub.answer : Nat := sorry
end

#guard_msgs in
run_cmd
  StubLinter.stubLinter.run (Lean.mkNode ``Lean.Parser.Command.eoi #[Lean.mkAtom ""])

-- A `private def foo.answer` paired with a `private @[question value] theorem foo` is allowed.
#guard_msgs in
private def priv_stub.answer : Nat := sorry

/-- Private value question paired with a private `.answer` stub. -/
@[category research open, question value]
private theorem priv_stub : priv_stub.answer = 0 := by
  sorry

#guard_msgs in
run_cmd
  StubLinter.stubLinter.run (Lean.mkNode ``Lean.Parser.Command.eoi #[Lean.mkAtom ""])

-- A bare `def answer` inside a namespace is still flagged immediately (and not double-reported at eoi).
namespace BareAnswerNs

/--
warning: Placeholder definitions (e.g., `def foo : Type := sorry`) are not allowed.

Note: This linter can be disabled with `set_option linter.style.stubs false`
-/
#guard_msgs(warning) in
def answer : Nat := sorry

end BareAnswerNs

#guard_msgs in
run_cmd
  StubLinter.stubLinter.run (Lean.mkNode ``Lean.Parser.Command.eoi #[Lean.mkAtom ""])
