# Lean continuation: verified components, incomplete full proof

This directory contains 7 Lean 4 modules extending the 9 base modules. It is a **partial formalization, not whole-paper Lean validation**.

## Verified in this checkpoint

Seven additional modules are compiled together with the nine base modules (`Core`..`Witnesses` and `supplement/FinalSplice.lean`). Lean constructs the exact group presentation, the rooted subgroup and its action, and proves that a suitable finite action gives a positive periodic solution. It constructs the first-return permutation on any finite marked section and proves the cyclic routing and distinguished-permutation splice. It also proves the relative link and its short-cycle angle profile uniformly in the parameter for `k >= 3`.

Unformalized components remain documented in [../DEPENDENCIES.md](../DEPENDENCIES.md), including the construction of legal finite rooted actions, relative chart geometry in the actual complex, selective Dehn filling, the finite quotient and packet source, and full marked-relator gluing.

## Reproduce

Use Lean 4.19.0 (commit `6caaee842e94`) and the Mathlib source checkout at `c44e0c8ee63ca166450922a373c7409c5d26b00b`. From the Mathlib checkout with the pinned Lean on PATH:

```sh
lake exe cache get Mathlib/GroupTheory/Perm/Cycle/Basic.lean Mathlib/Data/Fin/Basic.lean Mathlib/Tactic.lean Mathlib/GroupTheory/PresentedGroup.lean Mathlib/GroupTheory/GroupAction/Quotient.lean Mathlib/GroupTheory/Perm/Fin.lean Mathlib/Combinatorics/SimpleGraph/Girth.lean
```

Then, from this repository root:

```sh
bash formalization/continuation/verify.sh /absolute/path/to/mathlib4
```

The script verifies the pins, records SHA-256 fingerprints for all 16 sources, rejects proof placeholders, compiles with warnings treated as errors and prints the selected declarations' dependencies. There are no tracked compiled artifacts.

