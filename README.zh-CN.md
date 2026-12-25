# 正整数上一类迭代方程的周期位移解

[English](README.md)

孙语锋（[sundaemon2003@gmail.com](mailto:sundaemon2003@gmail.com)）

论文《正整数上一类迭代方程的周期位移解》（*Periodic displacement in an iterative equation on the positive integers*）的中英文稿、LaTeX 源码、小参数算例的 Node.js 验证脚本，以及 46 个 Lean 4 部分形式化模块。

- 英文论文 PDF：[paper/en/Periodic_Displacement_in_an_Iterative_Equation.pdf](paper/en/Periodic_Displacement_in_an_Iterative_Equation.pdf)
- 中文论文 PDF：[paper/zh/manuscript.pdf](paper/zh/manuscript.pdf)
- LaTeX 源码：[paper/shared/](paper/shared/)、图表 [paper/figures/](paper/figures/)、参考文献 [paper/references.bib](paper/references.bib)

## 问题与主要结论

设 $\mathbb{N} = \{1, 2, \dots\}$。对正整数 $k$，考虑迭代函数方程
$$f(f(n)) = f(n + 1) + k, \qquad f \colon \mathbb{N} \to \mathbb{N}.$$

除平凡平移解 $f(n) = n + k + 1$ 外，论文证明对每个 $k \ge 1$，都存在非平移解 $f \colon \mathbb{N} \to \mathbb{N}$ 和整数 $p \ge 2$，使 $f(n + p) = f(n) + p$ 对一切 $n \ge 1$ 成立（即 $f(n) - n$ 为周期数列）。固定每个 $k \ge 2$ 时，首项 $f(1)$ 和位移的最小周期都无上界。

当 $k = 1$ 时，取前六项为 $(3, 10, 11, 6, 1, 2)$ 并按 $f(n + 6) = f(n) + 6$ 延拓即可得到一个解。对一般 $k \ge 2$，解由带进位标记的有限置换作用提升而来：先在保持给定有限子图不变的前提下将指定生成元的多个循环接成一个，再由此构造正整数解。该拼接方法同样适用于含逆字母的关系，包括受影响路径发生重叠的情形。

## 数学证明、程序验证与 Lean 形式化的区别

1. 论文中的全参数存在性定理（所有 $k \ge 1$ 以及 $k \ge 2$ 时的首项与最小周期无界性）由论文的数学证明确立。
2. [certificates/](certificates/) 与 [verification/](verification/) 中的 5 个 Node.js 脚本复现 $k=1$ 显式解、$k=2$ 局部核与半径 1 根分离、$k=3,4$ 相对三角核以及 24 点亏格 2 曲面拼接算例的精确数据。这些程序只核验具体的小参数算例和局部模型，不替代一般情形的存在性证明。
3. [formalization/](formalization/) 包含 46 个 Lean 4 模块（Lean `4.19.0`，Mathlib `v4.19.0`），在不使用 `sorry`、`admit`、`native_decide` 或自定义公理的条件下，形式化了进位提升、图卡进位计数、有限通道路由、匹配弧重接、曲率不等式、首项与周期界、小参数算例核验以及部分中间接口引理。**论文中的无条件主定理尚未完全通过 Lean 验证**，几何双曲性/CAT(0)、虚特殊性、选择性 Dehn 填充和有限商构造等步骤尚未形式化。详细范围见 [formalization/VERIFICATION_STATUS.md](formalization/VERIFICATION_STATUS.md) 与 [formalization/DEPENDENCIES.md](formalization/DEPENDENCIES.md)。

## 验证与编译

- 运行全部 5 个小参数算例验证（需 Node.js）：`bash verification/verify.sh`
- 编译论文：见英文 [README.md](README.md#verification-and-building) 或运行 `paper/build.sh`
- 检查 Lean 4 模块：见 [formalization/README.md](formalization/README.md)（全部 46 个模块可运行 `bash formalization/original-interfaces/verify.sh /path/to/mathlib4`）

## 许可与版权

完整条款见 [LICENSE](LICENSE)。

- 验证脚本、有限数据文件与原创 Lean 4 代码（`verification/`、`certificates/`、`formalization/`、`paper/build.sh`、`paper/compare_editions.py`）采用 MIT 许可。
- 论文正文与原创图表（`paper/en/`、`paper/zh/`、`paper/shared/`、`paper/figures/`、`paper/references.bib`）保留作者版权（Copyright (c) 2026 孙语锋，All rights reserved），仅供阅读与学术参考。
- Lean 4（`v4.19.0`）和 Mathlib4（`v4.19.0`）采用 Apache-2.0 许可，未内嵌在本仓库中。
