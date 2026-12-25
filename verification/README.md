# Finite Certificate Verification

This directory contains self-contained Node.js scripts (no external npm dependencies) that regenerate and check the finite certificates stored in [../certificates/](../certificates/).

## Scripts

- `verify-k1.js`: Checks the explicit period-6 solution for `k = 1` (`f(1..6) = 3, 10, 11, 6, 1, 2`).
- `verify-z3a-core.js`: Recomputes the 6-layer `k = 2` local core (`k2-core.json`), checking closure, terminal counts, and absence of cycles.
- `verify-k2-root-separation.js`: Recomputes the radius-1 rooted neighborhood for `k = 2` (`k2-root.json`), checking separation between the root `O` and its `F`-neighbor `D0` along directed `T` paths.
- `verify-relative-core.js`: Recomputes the relative-triangle cores for `k = 3` and `k = 4` (`relative-core.json`), checking vertex/edge/triangle counts and `2(k + 1)` distinct terminal labels.
- `verify-signed-surface-sewing.js`: Checks the 24-point genus-2 signed-relator sewing example (`surface.json`), verifying that three 8-cycles merge into a single 24-cycle while preserving the marked edge.

## Running Verification

Requires Node.js (tested with Node 18+):

```bash
bash verification/verify.sh
```

Or run each script individually with `node verification/verify-*.js`.

**Scope note**: These scripts replay finite examples and small-parameter local models (`k = 1, 2, 3, 4` and the 24-point surface-group example). They do not verify the general all-parameter geometric existence proof in the paper.
