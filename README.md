# Chromatic Number Bounds for Square-Complementary Graphs

**idyllic47 · November 29, 2026**  
[Preliminary paper (PDF)](paper/squco_chromatic.pdf) · [LaTeX source](paper/squco_chromatic.tex) · [Lean library](SqucoChromatic.lean) · [Repository URL](https://github.com/idyllic47/squco-chromatic-lean4)

A finite simple graph $G$ is **square-complementary** (squco) if its graph square $G^2$ is isomorphic to its complement $\overline{G}$. Question 30 of the 2024 Barbados Graph Theory Workshop asks whether $\chi(G)$ is bounded above by a universal constant across all squco graphs.

This standalone Lean 4.36.0 package formalizes the explicit $300{,}763$-vertex Singer cycle projective graph on $\mathbb{F}_{67}^3$ with $\chi(G) = \omega(G) = 67$, cyclotomic Gram-certificate lower bounds ($\chi \ge 6, 7, 9, 14$), general multi-coset spectral lower bounds, fixed-index quartic and characteristic-two impossibility theorems, pair-cover volume bounds, equi-fiber rigidity, and domination-number bounds.

### Lean-verified results

| Result | Module | Main declarations |
|---|---|---|
| $300{,}763$-vertex projective graph with $\chi = \omega = 67$ | [Singer67](SqucoChromatic/Singer67.lean), [ProjectiveConstruction](SqucoChromatic/ProjectiveConstruction.lean) | `Singer67.is_squco`, `Singer67.has_clique_67`, `Singer67.colors_at_least_67`, `Singer67.colorable_67`, `squco_of_secants` |
| Multi-coset spectral bound $d^2 \le (k-1)^2 m(q-d)$ and $q > e^4$ impossibility | [DesignSpectrum](SqucoChromatic/DesignSpectrum.lean) | `cosetUnion_coloring_bound`, `subgroup_coloring_bound`, `coloring_energy_bound`, `fixedIndex_difference_cover`, `no_squco_above_quartic` |
| Characteristic-two single-coset impossibility over $\mathbb{F}_{2^r}$ | [BinarySubgroups](SqucoChromatic/BinarySubgroups.lean) | `binary_subgroup_obstruction`, `binary_coset_obstruction` |
| Domination bound $\chi(G) \le \gamma(G)$ and full two-ball obstruction | [CoverBounds](SqucoChromatic/CoverBounds.lean) | `colorable_of_dominating_centers`, `obstruction_of_full_two_ball` |
| Pair-cover volume bounds and equi-fiber rigidity | [PairCover](SqucoChromatic/PairCover.lean), [FiberRigidity](SqucoChromatic/FiberRigidity.lean) | `pairCover_volume`, `pairCover_order`, `regular_pairCover_order`, `lifted_fiber_rigidity`, `uniform_fiber_rigidity` |
| Core invariants, Gram bounds, $C_{41}$, $C_{257}$, $\mathbb{F}_{17}^2$ witnesses | [Core](SqucoChromatic/Core.lean), [Base](SqucoChromatic/Base.lean) | `clique_iff_packing`, `squco_spanning_antichain`, `c257_not_6_colorable`, `blowups_not_6_colorable`, `plane_not_5_colorable` |
| Cyclotomic certificates $C_{1009}$ ($\chi \ge 9$) and $C_{8353}$ ($\chi \ge 14$) | [Cyclic1009](SqucoChromatic/Cyclic1009.lean), [Cyclic8353](SqucoChromatic/Cyclic8353.lean) | `c1009_is_squco`, `c1009_not_8_colorable`, `blowups_not_8_colorable`, `c8353_is_squco`, `c8353_not_13_colorable` |

### Reproduction

Run the following commands in PowerShell from the repository root (`leanprover/lean4:v4.36.0`, bundled `Std` only):

```powershell
$env:PATH = "$env:USERPROFILE\.elan\toolchains\leanprover--lean4---v4.36.0\bin;$env:USERPROFILE\.elan\bin;$env:PATH"
lake build
if ($LASTEXITCODE) { throw 'Build failed' }
foreach ($m in 'SqucoChromatic.Base','SqucoChromatic.Core','SqucoChromatic.CoverBounds','SqucoChromatic.DesignSpectrum','SqucoChromatic.BinarySubgroups','SqucoChromatic.PairCover','SqucoChromatic.FiberRigidity','SqucoChromatic.ProjectiveConstruction','SqucoChromatic.Singer67','SqucoChromatic.Cyclic1009','SqucoChromatic.Cyclic8353','SqucoChromatic') {
    lake env leanchecker --fresh $m
    if ($LASTEXITCODE) { throw "Kernel check failed for $m" }
}
rg -n '\b(sorry|admit|axiom|unsafe|partial|native_decide|ofReduceBool)\b' SqucoChromatic SqucoChromatic.lean
if ($LASTEXITCODE -ne 1) { throw 'Expected zero matches' }
foreach ($pass in 1,2) {
    pdflatex -interaction=nonstopmode -halt-on-error -output-directory=paper paper/squco_chromatic.tex
    if ($LASTEXITCODE) { throw "Paper build failed on pass $pass" }
}
```

All builds and kernel checks pass using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Manuscript preparation and packaging were AI-assisted. Released under the [MIT License](LICENSE).

## 中文说明

平方补图（squco）是指平方图 $G^2$ 与补图 $\overline{G}$ 同构的有限简单图。2024 年 Barbados 研讨会第 30 题询问所有平方补图的染色数 $\chi(G)$ 是否存在统一常数上界。本仓库收录不依赖机械枚举的 Lean 4.36.0 形式化成果：

- **67 色射影图构造**：在 $\mathbb{F}_{67}^3$ 上由 $\mathrm{PG}(2,67)$ 中 Singer 循环选取的 31 个射影方向生成 300,763 个顶点、2046 正则的平方补图，内核验证 $\chi=\omega=67$。
- **一般谱下界与代数排除**：证明多陪集加法 Cayley 图的整数二阶矩下界 $d^2\le(k-1)^2m(q-d)$、固定指数单陪集的四次界排除 $q>e^4$，以及任意指数下特征二域 $\mathbb{F}_{2^r}$ 单陪集的全面排除。
- **一般结构约束**：形式化支配数上界 $\chi(G)\le\gamma(G)$、边覆盖映射计数界 $n(d+1)^k\le n^k$、等大小纤维刚性 $\chi(G)=\chi(H)$、生成子图反链定理，以及 $C_{1009}$（$\chi\ge9$）、$C_{8353}$（$\chi\ge14$）等整数内积证书。
