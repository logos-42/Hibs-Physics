---
title: 隐纤维谱：从内部振动生成味基与质量基
source: session
created: 2026-12-01
last_confirmed: 2026-12-01
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [hidden-fiber, spectrum, neutrino, flavour, mass-basis, pmns, formalization]
status: current
---

# 隐纤维谱：从内部振动生成味基与质量基

## 1. 要改变什么前提

这一步不是继续写 `Fin 3`，而是改变“隐纤维”的前提：

\[
\text{隐纤维不是静止标签，而是有内部运动的振动空间。}
\]

若隐纤维内部运动完全静止，则只有相位标签，没有谱，也没有质量差。  
若每一根隐纤维有内部振动：

\[
\text{amplitude}\neq0,\qquad \text{freqSq}\ge0
\]

则：

\[
m^2=\text{freqSq}\times\text{normSq(amplitude)}
\]

质量来自内部运动没有停下来。

## 2. 需要的方法

方法分四步：

1. 把隐纤维写成抽象内部空间上的实向量；
2. 用正交归一的谱基作为质量基；
3. 用源耦合向量作为味基；
4. 用 Parseval 恒等式从味源与质量谱的重叠推出 PMNS 行单位性。

味指标 \(\alpha\) 和质量谱指标 \(\kappa\) 都是抽象有限类型。  
本模块**不写死** \(\alpha=\mathrm{Fin}\ 3\)。

## 3. Lean 结构

### HiddenVibration

```lean
HiddenVibration ι := {
  amplitude : ι → ℝ
  freqSq : ℝ
  freqSq_nonneg : 0 ≤ freqSq
  nonzero : ∃ i, amplitude i ≠ 0
}
```

质量平方：

```lean
vibrationMassSq v = v.freqSq * normSq v.amplitude
```

已证：

- `vibrationMassSq_nonneg`
- `reverseVibration_mass`

即振动质量非负，反向不改变质量。

### SpectralBasis

```lean
SpectralBasis ι κ := {
  modes : κ → ι → ℝ
  eigenvalues : κ → ℝ
  eigenvalue_nonneg : ∀ k, 0 ≤ eigenvalues k
  orthonormal : dot(modes k, modes l)=δkl
  parseval : dot u v = Σk dot(u,modes k) dot(v,modes k)
}
```

第 \(k\) 个质量模：

\[
m_k^2=\lambda_k\, \|v_k\|^2
\]

已证：

- `modeMassSq_nonneg`

### FlavourSpectrum

```lean
FlavourSpectrum ι α κ := {
  basis : SpectralBasis ι κ
  sources : α → ι → ℝ
  source_orthonormal : dot(source a, source b)=δab
}
```

PMNS：

\[
U_{ak}=\langle source_a, mode_k\rangle
\]

已证：

- `pmns_row_unitary`

由 Parseval 与源正交性推出，不把单位性输入为 PMNS 的字段。

## 4. 这解决什么

这一步把 PMNS 的结构来源推进了一层：

\[
\boxed{
PMNS = \text{味源向量与隐纤维质量谱模的重叠}
}
\]

并且行单位性来自谱完备性，而不是手工输入。

## 5. 仍不能解决什么

| 项目 | 状态 |
|---|---|
| 为什么 \(\alpha\) 的基数是 3 | 未推出 |
| 为什么谱有三个相关低模 | 未推出 |
| PMNS 三个角数值 | 未推出 |
| CP 相位 | 未推出，需要复/holonomy 版 |
| 精确质量 | 未推出，需要具体 \(\lambda_k\) |
| 截面 | 未推出 |

代码中显式登记：

```lean
ThreeFlavoursFromSpectrum := False
```

意思是：本模块不把三味写成前提。

## 6. 编译状态

```bash
lake build ProjectionPhysics.Explorations.HiddenFiberSpectrum
```

结果：

- Build completed successfully
- 无 error
- 无 sorry / admit
- 仅有 Mathlib module 迁移警告

## 7. 文件与前置

- Lean：`ProjectionPhysics/Explorations/HiddenFiberSpectrum.lean`
- 前置页：`theory-neutrino-recombination.md`
- 关联页：`theory-neutral-hidden-oscillation.md`
