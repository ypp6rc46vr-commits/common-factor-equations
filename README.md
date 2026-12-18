# Common factors under root collisions

**Sharp equation counts for common factors under root collisions**  
Jiming Zhang · 19 December 2026 · Research preprint, not peer reviewed

[English PDF](papers/common-factors/en/main.pdf) · [LaTeX](papers/common-factors/en/main.tex) · [Proof index](LEAN.md) · [Lean source](lean/) · [ZIP](lean-source.zip)

[中文译稿 PDF](papers/common-factors/zh/main.pdf) · [中文 LaTeX 源码](papers/common-factors/zh/main.tex)

中文译稿与英文预印本使用相同的定理和公式编号。这里的判定问题是：给定次数门槛 $k$，是否存在次数至少为 $k$ 的公因子？两版的 Lean 核验范围相同，均未经过外部同行评审。

When polynomial coefficients depend on parameters, roots can merge and entire polynomials can become zero. A test designed after inspecting the roots at one parameter value may fail at another. How few equations in the original coefficients are needed to test for a common factor, **without first splitting the family into cases**?

## Results

Let a monic polynomial of degree $d$ have at most $s$ distinct roots. The other $m$ polynomials have degrees strictly less than $b_1,\ldots,b_m$, where $1\le b_1\le\cdots\le b_m\le d$; zero polynomials are allowed. For $1\le k,s\le d$, the minimum number of simultaneous equations testing for a common factor of degree at least $k$ is

$$
\min(k,b_m)+\sum_{i<m}\min(b_i,k+s-1).
$$

Each fixed monic polynomial with **exactly** $s$ distinct roots already forces this bound. One list with integer coefficients attains it across all the promised inputs, over algebraically closed fields of any characteristic. On a fixed fiber with fewer distinct roots, the minimum can decrease.

For $k=1$, the paper also determines the extra cost of requiring homogeneity separately in each row of coefficients. A two-row example with lengths $2,s$ and $d=s\ge2$ needs only three unrestricted equations, versus $s+1$ scalar resultant tests with directions chosen before seeing the rows.

These are counts of equations defining a zero set, without auxiliary unknowns. They are not bounds on evaluation time, equation degree, or the number of generators of a particular ideal.

## Reproduction

Compile the standalone English source three times with pdfLaTeX in its directory. For the Chinese translation, run `xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex` three times in `papers/common-factors/zh` (tested with TeX Live 2024, ctex, Fandol and TeX Gyre Termes including the math font).

The [verification notes](LEAN.md) distinguish the seven checked declarations from the paper proofs. To check the files and build the Lean portion using elan:

```sh
shasum -a 256 -c SHA256SUMS
cd lean
lake exe cache get
lake build Check119
lake env lean Audit.lean
```

Lean 4.24.0 and mathlib are pinned. The [build log](build.log) and [signatures and axioms](audit.log) record a build from the extracted archive with cached external dependencies. The ZIP contains the same files as the tracked Lean tree. Its SHA-256 is `f5528697fdc482e1b561a7a54a51fe6bac7c7c5a09063f43b1552ca2179120e5`.

Generative AI tools were used in developing theorem proofs, writing Lean code, and drafting the manuscript. Internal AI-assisted checks are not external peer review. The [MIT license](lean/LICENSE) covers only the original Lean code, not the paper or third-party dependencies.
