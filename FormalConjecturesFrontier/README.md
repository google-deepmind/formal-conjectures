# Formal Conjectures Frontier

This library allows conjecture statements to use dependencies beyond Mathlib.
Tau Ceti is currently available. Follow the source folders, statement conventions,
and attributes described in [CONTRIBUTING.md](../CONTRIBUTING.md).

To propose a new dependency, open a [GitHub issue](https://github.com/google-deepmind/formal-conjectures/issues/new)
or start a thread in the [Formal Conjectures Zulip channel](https://leanprover.zulipchat.com/#narrow/channel/524981-Formal-conjectures)
to discuss it.

Build this library with:

```bash
lake --wfail build FormalConjecturesFrontier
```

Fetch the Tau Ceti cache before building additional Tau Ceti modules!
