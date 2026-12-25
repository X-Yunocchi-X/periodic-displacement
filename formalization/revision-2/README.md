# Second Lean checkpoint

This checkpoint is **not** a kernel proof of all original contributions
even under the cited-literature convention. It checks additional actual
mathematical arguments, while retaining the named missing inputs.

| Proof step | Checked declaration or remaining scope |
|---|---|
| From the actual presented group to relative vertex incidences | `RelativeTriangle.lineCoords`, `RelativeTriangle.actual_link`, `RelativeTriangle.incidence_egirth_ge_six` construct the \(\langle T\rangle\)-line equivalence, identify the actual translated-polygon corners with the integer link, transfer its girth. This does not yet build or verify the topological relative-core embedding and reduced disk diagram. |
| Free-group substitution | `Monodromy.basisAutomorphism` checks both directions on the free basis. This is not a Lean proof of the ordinary relative-core hyperbolicity argument. |
| Relators after a signed switch | `SignedSewing.checkedAction_generator` returns a genuine action of the presented group; the proof includes inverse letters and recovery of all starting vertices from the incidence data. Repeated visits to the same actual arrow are separate slots. |
| Simultaneous and overlapping rewirings | `SignedIncidence` derives relation compatibility from agreed data at the indexed signed slots and proves that old unmarked paths stay unchanged; overlapping cells are allowed if the stated data match. |
| Return visits and final true chart arrow | `SignedPortalComposition.sew_presented` composes the two rewirings, uses distinct visiting sheets, and moves the final support back from the donor portal to the actual protected source on the unmarked interval. It proves a genuine action with a single distinguished cycle and retains unmarked arrows on sheet zero. |
| Positivity and nontranslation from a suitable action | `Presentation.positive_periodic_from_rooted_action`, at the previous checkpoint, consumes the actual finite rooted action. The source and compatibility certificates needed to connect it to the original all-parameter theorem are not yet supplied. |
| Published results / their use | The checked modules use no user mathematical postulates, and do not invoke unformalized published theorems as hidden axioms; see `../DEPENDENCIES.md` for unclosed dependencies. |

## Reproduce and audit

Use the pinned Lean 4.19.0 and Mathlib commit
`c44e0c8ee63ca166450922a373c7409c5d26b00b`. Install the same official
cache import set as in `../continuation/README.md` (all final imports, including
`Mathlib/Combinatorics/SimpleGraph/Girth.lean`, are required). From the
repository root run:

```sh
bash formalization/revision-2/verify.sh /absolute/path/to/mathlib4
```

The actual build log records all 22 source checksums, fixed versions,
declaration-level axiom checks, and the strict compiler exits. The
paper wording and hypotheses of each checked statement still matter:
a certificate-to-action theorem is not a proof that the original input
satisfies every certificate field.

The next unclosed proof targets are the relative-core and reduced-disk
geometry, producing the selective-fill quotient while checking each
published theorem's hypotheses, finite quotient/clean-packet extraction,
and compiling the resulting concrete incidence certificates (including
all necessary rooted comparisons) for arbitrary parameters.
