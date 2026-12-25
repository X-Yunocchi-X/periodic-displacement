# Original proof interfaces: Lean modules

This directory contains 24 Lean 4 modules extending the earlier 22 modules (46 modules in total). This is **not** a completed Lean verification of the main theorem, even under the rule allowing cited published theorem inputs. No mathematical conclusions have been placed in an unreported project axiom.

## Newly checked original arguments

- **Selective filling, after an eligible stage is supplied.**
  SelectiveHeight defines witnesses using *actual* distinct cosets and
  intersections of conjugates, with the infinite nonparabolic definition
  of relative height. It checks that a maximal ordinary-height
  intersection is minimal among infinite such intersections, that
  absence of infinite peripheral intersections gives equality of ordinary
  and relative witnesses at positive size, and that the precise relative
  monotonicity direction therefore gives strict ordinary descent.
- **No accidental surviving cusp.** CuspProjection constructs explicit
  dyadic walks in a cyclic horoball and proves a bound for projecting
  shallow paths (including finite-peripheral excursions). CuspedPath
  constructs actual tagged vertices and edges, derives the depth bound
  from a comparison set lying at zero distinguished depth, projects the
  path, and derives lower bounds after conjugating an undistorted cyclic
  subgroup. SelectiveApplication connects the near-image comparison,
  explicit dyadic paths, bounded finite peripheral diameters and actual
  conjugate intersections to the original strict ordinary-height drop.
  FillingIteration derives finite termination and verifies composition
  of the separation and peripheral-injectivity requirements. Thus the
  original no-accidental-intersection and height-descent conclusions
  are no longer hypotheses. The hypotheses that an eligible quoted
  filling produces a particular quotient and comparison set are still
  external or unverified applications, not automatic consequences of
  the combinatorial construction.
- **Peripheral algebra and relative core.** CyclicPeripheral proves
  malnormality from the actual additive character and the published
  cyclic-centralizer property, and that a finite normal subgroup is
  trivial in the presence of a malnormal infinite cyclic subgroup.
  RelativeCoreVoltage checks actual right-coset membership of oriented
  chart voltages, exact edge and triangle lifting, and connectivity of
  the whole L-voltage development from connected template and generating
  seed loops. It checks the singular-disk arithmetic without assuming
  a simple boundary. These theorems do not claim a particular chart
  template has yet been supplied or that the disk diagram has been
  constructed.
- **Finite action input now closer to the construction.** RawOccurrence,
  DonorTables, ClosingFiber, ClosingTables and CleanPortalTables
  translate old signed and indexed incidence data into the earlier
  sewing certificate. No already-switched cells are inputs. They check
  both the donor switch and the second rotation of identical protected
  charts; the chosen source is the actual protected arrow. The
  finite-coset modules use the genuine nonnormal quotient R\Q. From a
  clean packet's representative words, its single-type injection and
  exhaustive old signed slot table, they derive the actual signed
  arrows, the old cell/slot coverage, the regular R-rotations and their
  compatibility. Finite root and global source selection are not a
  consequence of these existence-conditional interfaces.

## Remaining after the code in this checkpoint

1. **Relative core for the actual presentations.** Implement planar
   labelled ordinary van Kampen disks (with minimum-area cancellation),
   contraction of their T-edge forest, verification of incidence and
   of the exact reduced nonbacktracking link correspondence. Then
   mechanize the uniform finite chart table: every prescribed normal
   form label lies in its intended old L-coset, all required two-step
   link midpoints lie in the table, and this gives the local-3-convex input
   for the developed chart. The paper's exceptional k=2 geometric
   argument and arbitrary-radius comparison also remain distinct
   obligations. ALT04 gives a shorter paper adapter using ordinary
   disk contraction and systolic convexity; it does not prove the
   missing instances. The paper's group identification, mixed amalgam
   and final all-k application also remain to be assembled in Lean.
2. **Eligible selective quotient, and verifying the published hypotheses.**
   The subgroup chart still has to furnish the initial word quasiconvex
   and all-conjugate peripheral separation hypotheses. Instantiate the
   precise malnormal-core construction in the actual hyperbolic
   virtually special pair, check that adjoining the surviving cyclic
   peripheral gives another almost malnormal finite family of quasiconvex
   subgroups, and select cofinal compatible normal kernels which are
   sufficiently long and H-wide while leaving the cyclic kernel trivial.
   Build the filled pair and its old-image comparison with the actual
   induced cusped map; the quick projection proof cannot on its own
   certify that this map has no positive depth at an A cusp. Protect the
   finite outside list, the chosen nontrivial element, and malnormal A
   through each true stage. The verified finite iteration uses eligible
   stages; it does not construct one.
3. **Finite source and clean chart realization.** Establish rational
   linearity of the chosen filled group, pass to the semisimple-identity-component
   algebraic quotient without losing faithfulness (the finite-normal
   obstruction is now verified), and instantiate the fixed-prime
   matrix congruence groups. Apply the published uniform expansion
   statement to those groups and generators, and prove the paper's
   fixed-prime valuation estimates, uniform collision and conflict
   bounds, cut abundance and positive-probability disjoint selection in
   Lean. Finally instantiate the coset table input using the actual
   surviving distinct marked words and the exceptional degree-one
   protected chart, with comparisons for unbounded first term and the
   mixed commutator orbit. Having a checked constructor for an eligible
   table is not proof that the table can be found.

## Published statements: exact interfaces, not substituted results

- [Agol–Groves–Manning, Virtual Haken, Appendix A](https://ems.press/content/serial-article-files/26202?nt=1):
  Definition A.7 and §A.5 describe the malnormal core from infinite
  multiple intersections of a quasiconvex subgroup and the compatible
  kernel construction. Theorem A.21 supplies long relative filling,
  including embedding the peripheral quotients and finite-set
  injectivity. Neither statement is the custom "kill L and preserve A"
  theorem. The finite thresholds must be jointly met by our choice of
  kernels.
- [Agol–Groves–Manning, alternate MSQT](https://arxiv.org/abs/1405.0726),
  Theorem 2.6 is the relative-hyperbolicity criterion for an almost
  malnormal collection of quasiconvex subgroups in a word-hyperbolic
  group. Theorem 2.7 starts with a word-hyperbolic virtually special
  group and its relatively hyperbolic pair; beyond peripheral
  thresholds, if each peripheral quotient is hyperbolic and virtually
  special then the full quotient is hyperbolic and virtually special.
  It is not Corollary 2.8, which would require peripherally finite
  filling.
- [Groves–Manning, Quasiconvexity and Dehn filling](https://arxiv.org/abs/1708.07968):
  Proposition 4.5 assumes a relatively quasiconvex H in a relatively
  hyperbolic pair and sufficiently long H-wide filling; the image is
  relatively quasiconvex, uniformly, with the near-cusped-image bound
  for depth-zero geodesics furnished in the proof. Proposition 4.6
  gives the induced filling embedding; Proposition 4.7 keeps a given
  outside element outside the image under sufficiently long H-wide
  filling. Definition 7.1 uses infinite nonparabolic intersections;
  Theorem 7.15 bounds relative height in the new pair by relative height
  in the old pair under sufficiently long H-wide filling. It gives no
  automatic ordinary-height change when a peripheral survives.
- [Hruska, Relative hyperbolicity and relative quasiconvexity](https://msp.org/agt/2010/10-3/agt-v10-n3-p20-p.pdf):
  Theorem 1.5 makes an undistorted finitely generated subgroup relatively
  quasiconvex; Theorems 1.4 and 10.5 control distortion in terms of the
  induced peripherals. In the output case their use requires our
  no-infinite-induced-peripheral result.
- [Bridson–Haefliger, Metric Spaces of Non-Positive Curvature, III.Γ.3.10(1)–(2)](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/bridsonhaefligerx.pdf#page=485):
  an infinite-order element of a word-hyperbolic group determines a
  quasi-geodesic embedded cyclic orbit and has virtually cyclic
  centralizer. The first part supplies the lower bound used in
  SelectiveApplication; in a torsion-free group the latter centralizer
  is infinite cyclic for the character-based malnormality argument.
- [Salehi Golsefidy, Super-approximation II, Theorem 1](https://doi.org/10.4171/JEMS/883):
  the fixed-prime-power expansion implication applies to a fixed finite
  symmetric matrix generating set over a localized integer ring with
  perfect rational Zariski identity component. The group's faithful
  representation, the perfectness check, and all transfer to the
  particular finite Schreier action and clean-cut selection are our work.
- For the purely combinatorial core route, ALT04 records the exact
  JŚ Proposition 4.2/Corollary 7.5/Lemma 7.7 and
  Haglund–Świątkowski Proposition 4.9 conclusions, and the missing
  application hypotheses. Those results do not prove a concrete chart
  to be locally 3-convex for us.

A new scoped scan of the pinned Mathlib tree found no implementation
matching H-wide filling, the malnormal special quotient theorem, ordinary
reduced van Kampen diagrams, or super-approximation. Some published newer
Lean work has reusable hyperbolicity/geometry components, but those do
not provide the problem-specific chart, diagram contraction, or filling
applications; see the preceding ALT02 and this ALT04. The obstacle is
real missing mathematical infrastructure and adapters in this work,
not a compiler failure on the verified modules. No claim is made that
there is no possible formal route or that no other Lean project can help.

## Reproduce

Use Lean 4.19.0 (6caaee842e94) and Mathlib
c44e0c8ee63ca166450922a373c7409c5d26b00b. Reuse the pinned cache bootstrap
for the prior revision, adding Mathlib/GroupTheory/Coset/Basic.lean.
From the repository root run:

    bash formalization/original-interfaces/verify.sh /absolute/path/to/mathlib4

The warning-as-error build prints each source hash, selected axiom reports
and the individual compiler status. Only standard Lean logical axioms
are used for the checked declarations; explicit hypotheses remain visible
on the statements. No paper changed or was submitted.

### Additional discharged interfaces

The kernel-choice theorem in WideKernels chooses an actual finite-index
normal subgroup under all the supplied finite-index subgroup restrictions
and avoids finitely many forbidden elements using residual finiteness.
It also verifies the exact Groves–Manning (B,S)-wide condition for the
trivial kernel and shows that adding its trivial normal-closure term
does not change the quotient. Geometric production of the finite list
of compatible peripheral restrictions at each stage is still an
application obligation.

ContractedFaces formally identifies old face cycles with the first
returns on the retained darts and identifies the precise surviving dart
set of each face. The leftover adapter still must identify this
first-return permutation as the actual face permutation of a contracted
forest in a labelled planar disk and prove the vertex rotation,
simpliciality, Euler and cancellation assertions.

CollisionFiber checks the exact finite collision size from a lower bound
on a cyclic conjugacy orbit via its stabilizer. Constructing those orbit
lower bounds from matrix valuations, and counting and simultaneously
meeting all the cuts, remain unverified Lean work.

The pooled finite-action destination is now connected: given actual
selected clean donor phases in the nonnormal quotient, a disjoint
protected single-copy root, and the original word/slot table, CosetPool
produces CleanPortalTables. The three pooling modules combine only
disjoint local incidences; the compatible-motion subgroup is the actual
image of the product of the local R-actions. RootCosetTable checks the
degree-one root directly, where left multiplication by R does not
create R distinct copies. CleanPortalTables then invokes the compiled
two-switch theorem and produces a single distinguished cycle.
What is not yet certified is the existence of those particular
selected phases, the exact source chart for the general parameters,
and the protected comparisons needed by the original theorem.
