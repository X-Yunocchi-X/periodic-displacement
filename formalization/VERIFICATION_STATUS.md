# Formal verification status

**Partial. The unconditional paper theorem is not Lean-verified.** Run `bash verify.sh /path/to/mathlib4` (for the 8 core modules) or `bash original-interfaces/verify.sh /path/to/mathlib4` (for all 46 modules) to reproduce the pinned build and source-level check; exact hypotheses, imported modules, and the scope of every theorem are explained in [README.md](README.md).

The verified chain includes arbitrary-(k) marked-slot carry matching and the positive-integer lift, algebraic finite routing, matched path replacements, first-term and period arithmetic, finite curvature inequalities, the two local folding records, the k=2 fixed radius-one walk check, the complete k=1 witness, and the 24-point surface certificate. A check of finite data is not a formal proof that the infinite geometry has the stated local model.

A separately compiled ninth module, `supplement/FinalSplice.lean`, proves cycle joining for one mark per old cycle as an abstract permutation statement; it does not close the geometric relator-incidence chain.
