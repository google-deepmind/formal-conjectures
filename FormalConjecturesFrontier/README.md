# Formal Conjectures Frontier

This library allows conjecture statements to use dependencies beyond Mathlib.
[Tau Ceti](https://github.com/TauCetiProject/TauCeti) and
[PaperLib](https://github.com/google-deepmind/formal-papers) are dependencies. Follow
the source folders, statement conventions, and attributes described in [CONTRIBUTING.md](../CONTRIBUTING.md).

Prefer a simple statement using Mathlib in `FormalConjectures/` when it expresses the
source faithfully. Use Frontier when an external library provides substantial definitions
or theory needed for the statement.

To propose a new dependency, open a [GitHub issue](https://github.com/google-deepmind/formal-conjectures/issues/new)
or start a thread in the [Formal Conjectures Zulip channel](https://leanprover.zulipchat.com/#narrow/channel/524981-Formal-conjectures)
to discuss it.

PaperLib provides the shared library from GDM's Formal Papers repository. Its root
module is empty; import the specific `PaperLib.*` modules needed by a statement.
The pinned revision requires Lean, Mathlib, and Tau Ceti 4.37.0. Using these modules
requires upgrading this project from Lean 4.34.1.
