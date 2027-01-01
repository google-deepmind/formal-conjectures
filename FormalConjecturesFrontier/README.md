# Formal Conjectures Frontier

This library allows conjecture statements to use dependencies beyond Mathlib.
[Tau Ceti](https://github.com/TauCetiProject/TauCeti) and
[Physlib](https://github.com/leanprover-community/physlib) are available.
Physlib includes the `QuantumInfo` library for quantum information theory.
Follow the source folders, statement conventions,
and attributes described in [CONTRIBUTING.md](../CONTRIBUTING.md).

Prefer a simple statement using Mathlib in `FormalConjectures/` when it expresses the
source faithfully. Use Frontier when an external library provides substantial definitions
or theory needed for the statement.

To propose a new dependency, open a [GitHub issue](https://github.com/google-deepmind/formal-conjectures/issues/new)
or start a thread in the [Formal Conjectures Zulip channel](https://leanprover.zulipchat.com/#narrow/channel/524981-Formal-conjectures)
to discuss it.
