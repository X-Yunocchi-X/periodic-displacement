# Lean validation: precise coverage and open obligations

This is a **partial formalization of the paper**, not a Lean proof of its all-parameter existence theorem. It formalizes substantial deterministic portions and fixed certificates. The group-theoretic source of the required finite actions has not been formalized and is not inserted as an axiom.

## Fixed executable setup

- Lean **4.19.0**, release commit **6caaee842e94**.
- Mathlib **v4.19.0**, commit **c44e0c8ee63ca166450922a373c7409c5d26b00b**; upstream Lake dependency revisions are pinned by that checkout's manifest. The official Mathlib cache successfully installed 2781 artifacts for the required imports.
- `BUILD.log` records an executed strict build of the exact artifact sources, with SHA-256 hashes, versions, exit results, and printed axiom dependencies. The only reported axiom names are standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`. Some finite certificates are axiom-free. There are no user-declared axioms, proof placeholders, or native compiler decision shortcuts. Proof terms for the finite checks are obtained by ordinary kernel reduction through `decide`.

Reproduce: with the pinned Lean executables on PATH and the pinned Mathlib source at `/path/to/mathlib4`, first run inside Mathlib:

```bash
lake exe cache get Mathlib/GroupTheory/Perm/Cycle/Basic.lean Mathlib/Data/Fin/Basic.lean Mathlib/Tactic.lean
```

From this directory run:

```bash
bash verify.sh /path/to/mathlib4 2>&1 | tee BUILD.log
```

The verification script checks both pinned versions, makes a temporary build directory, treats warnings as errors, disallows proof shortcuts by source check, and prints source hashes and main axiom reports. No Mathlib checkout, binary toolchain, or build output is part of this artifact.

## What the kernel checked

| File | Exact mathematical scope |
|---|---|
| `Core.lean` | Phase-and-depth encoding and decoding; bounded-step carry identity; exact recurrence from equal phase and carry; positivity and true periodic displacement on the intended 1-based positive ray; nonstandard output from a nonstandard phase; output-range membership criterion using phase inverses. |
| `Chart.lean` | For arbitrary k, successor carries counted by indexed terminal visits; both sides of the high-chain chart have exactly the same carry totals, counting multiplicities; the positive periodic nonstandard solution follows from the finite phase relation, injective phase model, high-chain equations, and nonstandard phase witness. These are theorem hypotheses, not an existence argument. |
| `Portal.lean` | In a finite group, the allowed factors alpha U express every element of their generated group by positive words; there are nonempty idle words. A transitive action admits successive nonempty visit blocks and an allowed retreat restoring the total return permutation to identity. The statement uses a generic group action; it does not claim to construct charts or glue physical covering spaces. |
| `Rewire.lean` | If each indexed high arc's matching square commutes, replacing high arcs preserves the endpoints of a chronological relator with arbitrarily many such arcs. A transported start is checked via its stated start-matching equivalence. The geometry connecting field incidences to these matching hypotheses is not formalized. |
| `CurvatureArithmetic.lean` | Exact two-rung and many-rung inequalities; flat and nonflat numerical angle counts; the 21-perimeter bound using explicit ordinary disk incidence and angle-sum hypotheses. No van Kampen diagram, CAT(0), nor hyperbolicity existence theorem is asserted by Lean. |
| `PeriodBounds.lean` | For an arbitrary injective purely periodic recurrence, sum of phase carries is k+1 and the first term is at most (k+2)p. The finite rooted separation condition implies a large first term in the constructed lift. |
| `GeometryCertificates.lean` | Independently checks the two fixed k=3,4 integer-gauge tables: edge reciprocity, distinct indexed germs, all two-step-link midpoints, third arrows for all three relative corner types, seed chart words, and eight/ten distinct terminal labels. Also checks absence of directed T paths both ways between the root and its F-neighbor in the archived 114-vertex k=2 radius-one table. The correctness of the geometric completion algorithm and its relation to the infinite hull are **not** claimed here. |
| `Witnesses.lean` | Positive k=1 witness valid at every index, not merely residues; first six entries, genuine nonstandardness, exact two holes. The 24-point genus-two certificate verifies all generator permutations, each relator trace before/after the last splice, intermediate 8-cycles, one full final cycle and its retained marked edge. |

## What is not formalized

The missing proof of the **finite action exists with the chart and one full T cycle** is not a single arithmetic lemma. The paper proves this using geometric and finite-quotient results, including the following reusable blocks:
- The relative-triangle complex, lifted convex gauge core and full geometric CAT(0)/quasiconvex/peripheral-avoidance consequences; the numerical angle calculation alone does not prove word hyperbolicity in Lean.
- The hyperbolic free-by-cyclic group cubulation and virtual specialness chain; selective Dehn filling (including preserving the cyclic peripheral, reduction of height, and separation of the chart labels).
- The finite-image source via algebraic groups and fixed-prime super-approximation, and the full probabilistic disjoint-packet extraction.
- The full indexed incidence complex, graph cutting/pasting and final topology of all cycles; the algebraic routing and matched-path implications above are verified, not yet a full Lean implementation of that topology.
- The simultaneous mixed/amalgam application remains a paper proof; the compiled 24-point surface certificate is a different concrete application.

The pinned Mathlib source repository was checked for library support. This revision has permutation cycles, free groups and abstract algebra/topology, but the searched file and symbol namespaces do not supply the exact geometric package needed here (relative hyperbolicity, special cube-complex quotient theorem, quasiconvex Dehn filling, or fixed-prime super-approximation). This is a scoped statement about the pinned checkout and checked sources, not a claim that no Lean project anywhere discusses these notions. Current upstream [FormalConjectures group hyperbolicity development](https://google-deepmind.github.io/formal-conjectures/src/FormalConjecturesForMathlib/Geometry/Group/Hyperbolic/) provides some definitions and ongoing upstreaming, not a formal substitute for the above chain in this pinned build.

The natural next deliverable is a concrete Lean combinatorial model of arbitrary finite action, indexed relator cells and exact high-arc switches, followed by geometry and source theorems as separate projects. Do not label the unconditional paper theorem as Lean-verified until those are connected without added axioms.

