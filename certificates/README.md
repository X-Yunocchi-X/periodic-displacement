# Finite Certificates

This directory stores the exact reference outputs for the small-parameter and surface-group examples cited in the paper:

| File | Description | Verifier |
| :--- | :--- | :--- |
| `k1.txt` | Explicit `k = 1`, period-6 nontranslation solution and range summary | `../verification/verify-k1.js` |
| `k2-core.json` | Six-layer local core for `k = 2` (closure, layer counts, terminal counts, cycle check) | `../verification/verify-z3a-core.js` |
| `k2-root.json` | Radius-1 rooted neighborhood for `k = 2` (114 vertices; absence of directed `T`-paths between `O` and `D0`) | `../verification/verify-k2-root-separation.js` |
| `relative-core.json` | Relative-triangle core data for `k = 3` (`11` vertices, `37` edges, `23` triangles) and `k = 4` (`13`, `43`, `26`) | `../verification/verify-relative-core.js` |
| `surface.json` | 24-point signed-relator sewing certificate (merging three 8-cycles into one 24-cycle) | `../verification/verify-signed-surface-sewing.js` |

Run `bash verification/verify.sh` from the repository root to regenerate each file and verify byte-for-byte agreement along with structural assertions.

These certificates support specific small-parameter and illustrative examples; the all-parameter existence theorem is proved mathematically in the paper.
