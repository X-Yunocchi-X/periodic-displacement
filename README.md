# Periodic Displacement in an Iterative Equation on the Positive Integers

[中文](README.zh-CN.md)

Yufeng Sun ([sundaemon2003@gmail.com](mailto:sundaemon2003@gmail.com))

Manuscript, finite computational checks, and partial Lean 4 formalization for the paper *Periodic displacement in an iterative equation on the positive integers*.

- Paper (English): [paper/en/Periodic_Displacement_in_an_Iterative_Equation.pdf](paper/en/Periodic_Displacement_in_an_Iterative_Equation.pdf)
- Paper (Chinese): [paper/zh/manuscript.pdf](paper/zh/manuscript.pdf)
- LaTeX sources: [paper/shared/](paper/shared/), [paper/en/manuscript.tex](paper/en/manuscript.tex), [paper/zh/manuscript.tex](paper/zh/manuscript.tex), figures in [paper/figures/](paper/figures/), bibliography in [paper/references.bib](paper/references.bib)

## Main result

Let $\mathbb{N} = \{1, 2, \dots\}$. For each positive integer $k$, consider
$$f(f(n)) = f(n + 1) + k, \qquad f \colon \mathbb{N} \to \mathbb{N}.$$

Besides the translation $f(n) = n + k + 1$, the paper proves that for every $k \ge 1$ there exist a nontranslation solution $f$ and an integer $p \ge 2$ such that $f(n + p) = f(n) + p$ for all $n \ge 1$ (so $f(n) - n$ is periodic). For each fixed $k \ge 2$, both $f(1)$ and the least period of $f(n) - n$ can be made arbitrarily large.

For $k = 1$, taking $(f(1), \dots, f(6)) = (3, 10, 11, 6, 1, 2)$ and extending by $f(n + 6) = f(n) + 6$ gives an explicit solution. For $k \ge 2$, solutions are lifted from finite permutation actions with prescribed carry markings, obtained by joining cycles of a distinguished generator without altering a prescribed finite subdiagram. The cycle-joining construction also applies to signed relators, including cases where the affected relator paths overlap.

## Proof, finite checks, and Lean status

The three parts of this repository have different roles:

1. The unconditional all-parameter theorem ($k \ge 1$, unbounded $f(1)$ and least period for $k \ge 2$, and the signed-relator extension) is proved mathematically in the paper.
2. [certificates/](certificates/) and [verification/](verification/) contain five Node.js scripts and their exact outputs for the $k = 1$ solution, the $k = 2$ local core and radius-1 root separation, the $k = 3, 4$ relative-triangle cores, and a 24-point genus-2 signed-relator sewing example. These check specific finite examples and local models, not the general geometric existence proof.
3. [formalization/](formalization/) contains 46 Lean 4 modules (Lean `4.19.0`, Mathlib `v4.19.0`) covering deterministic pieces of the argument: carry lifts, high-chain carry accounting, finite portal routing, matched-arc rewiring, curvature arithmetic, period and first-term bounds, finite certificate checks, signed-relator sewing abstractions, and coset-pool interfaces. They compile without `sorry`, `admit`, `native_decide`, or custom axioms. **The main existence theorem in the paper is not fully formalized in Lean.** The geometric hyperbolicity/CAT(0), virtual specialness, selective Dehn filling, and finite-quotient source steps remain outside Lean. See [formalization/VERIFICATION_STATUS.md](formalization/VERIFICATION_STATUS.md) and [formalization/DEPENDENCIES.md](formalization/DEPENDENCIES.md) for the exact scope.

## Layout

- `paper/`: English and Chinese PDFs, shared bilingual LaTeX sources, TikZ figures, BibTeX, and build script
- `certificates/`: recorded outputs for the $k = 1, 2, 3, 4$ and 24-point surface examples
- `verification/`: standalone Node.js scripts that regenerate and check `certificates/`
- `formalization/`: 46 Lean 4 modules, toolchain and Mathlib pins, and verification scripts

## Verification and building

Replay all five finite checks (requires Node.js):

```bash
bash verification/verify.sh
```

Build the manuscript with Tectonic (`0.17.0`+, Python 3, Noto Serif CJK SC):

```bash
cd paper && bash build.sh
```

Or compile with `xelatex` and `bibtex` (the Chinese edition uses `Noto Serif CJK SC` when available, falling back to `FandolSong-Regular` or `SimSun`):

```bash
cd paper
xelatex -jobname=manuscript-en "\def\SelectedLanguage{0}\input{shared/main.tex}"
bibtex manuscript-en
xelatex -jobname=manuscript-en "\def\SelectedLanguage{0}\input{shared/main.tex}"
xelatex -jobname=manuscript-en "\def\SelectedLanguage{0}\input{shared/main.tex}"
```

(Pass `\SelectedLanguage{1}` and `-jobname=manuscript-zh` for the Chinese edition.)

Check the partial Lean 4 formalization with Lean `4.19.0` (commit `6caaee842e94`) and Mathlib `v4.19.0` (commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`) cached locally:

```bash
# Core 8 modules
bash formalization/verify.sh /path/to/mathlib4

# All 46 modules
bash formalization/original-interfaces/verify.sh /path/to/mathlib4
```

## Citation

See [CITATION.cff](CITATION.cff), or:

```bibtex
@misc{sun2026periodic,
  author = {Yufeng Sun},
  title  = {Periodic displacement in an iterative equation on the positive integers},
  year   = {2026}
}
```

## License

See [LICENSE](LICENSE) for full terms.

- Verification scripts, finite certificates, and original Lean 4 code (`verification/`, `certificates/`, `formalization/`, `paper/build.sh`, `paper/compare_editions.py`): MIT License.
- Paper text and original figures (`paper/en/`, `paper/zh/`, `paper/shared/`, `paper/figures/`, `paper/references.bib`): Copyright (c) 2026 Yufeng Sun. All rights reserved.
- Lean 4 (`v4.19.0`) and Mathlib4 (`v4.19.0`) are Apache-2.0 and are not vendored in this repository.
