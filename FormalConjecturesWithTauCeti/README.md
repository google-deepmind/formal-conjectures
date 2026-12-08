# Conjectures using Tau Ceti

Put problem statements that need Tau Ceti in this directory. Follow the source folders,
statement conventions, and attributes described in [CONTRIBUTING.md](../CONTRIBUTING.md).

Import `FormalConjecturesWithTauCeti` for the standard FC utilities. Tau Ceti's root
module is empty, so also import the specific `TauCeti.*` modules your statement needs.

Files in `FormalConjectures/` must not import this library or Tau Ceti, directly or
through another module. The import linter checks this boundary.

Build this library with:

```bash
lake --wfail build FormalConjecturesWithTauCeti
```

Fetch the Tau Ceti cache before building additional Tau Ceti modules. Cached artifacts
must match the project's Lean and Mathlib versions.
