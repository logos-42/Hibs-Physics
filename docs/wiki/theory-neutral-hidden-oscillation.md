---
title: 电中性隐纤维环流：中微子前提的形式化重述
source: session
created: 2026-12-01
last_confirmed: 2026-12-01
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [neutrino, hidden-fiber, circulation, lepton-number, mass, formalization]
status: current
---

# 电中性隐纤维环流：中微子前提的形式化重述

## 1. 假设重述

用户假设：

1. 散度方向产生电荷；
2. 隐纤维内部存在一种“上下/环向”振动；
3. 该环流方向与散度方向不同，因此不产生净电荷；
4. 但环流对空间流有非零流强，所以贡献质量；
5. 环流取向区分 ν 与 ν̄；
6. 流动反向翻转取向，但不改变质量。

本页把它写成 Lean 结构，并检查能推出什么。

对应 Lean：`ProjectionPhysics/Explorations/NeutralHiddenOscillation.lean`。

## 2. 形式化对象

离散隐纤维环：

```lean
HiddenCycle n := Fin n → ℝ
```

离散散度：

\[
(\operatorname{div}h)_i=h_{i+1}-h_i
\]

无散度环流：

\[
\operatorname{IsDivFree}(h):=\forall i,\ (\operatorname{div}h)_i=0
\]

环流总量：

\[
\Gamma(h)=\sum_i h_i
\]

隐纤维流强 / 质量平方：

\[
m_{\rm hidden}^2=\sum_i h_i^2
\]

取向符号：

\[
\ell=\operatorname{sign}\Gamma(h)
\]

## 3. 已证定理

| 编号 | 定理 | 内容 |
|---|---|---|
| NHO1 | `divCycle_reverse` | 环流反向使散度变号 |
| NHO2 | `divFree_reverse_iff` | 无散度性在反向下保持 |
| NHO3 | `circulation_reverse` | \(\Gamma(-h)=-\Gamma(h)\) |
| NHO4 | `hiddenMassSq_reverse` | \(m^2(-h)=m^2(h)\) |
| NHO5 | `hiddenMassSq_nonneg` | 隐纤维质量平方非负 |
| NHO6 | `orientationSign_neg` | 非零环流取向在反向下变号 |
| NHO7 | `HiddenNeutrino` | 电中性隐纤维振子：无散度 + 非零环流 |
| NHO8 | `unitHiddenNeutrino` | 常值 +1 环流给出最小存在性见证 |
| NHO9 | `hidden_neutral` | 隐纤维环流不产生电荷 |
| NHO10 | `anti_hidden_mass_sq` | ν 与 ν̄ 质量相同 |
| NHO11 | `anti_hidden_lepton_sign` | ν 与 ν̄ 轻子号相反 |
| NHO12 | `weak_chirality_not_from_hidden_orientation` | 弱手征尚未从取向推出 |

## 4. 能解释什么

这套形式化能解释：

1. **电中性**  
   隐纤维环流无散度，所以 \(q=0\)。

2. **质量不来自电荷**  
   质量平方来自隐纤维流强 \(\sum h_i^2\)，不是来自散度。

3. **ν 与 ν̄ 的区分**  
   散度同为 0，但环流取向相反：
   \[
   \ell_\nu=-\ell_{\bar\nu}
   \]

4. **正反中微子同质量**  
   质量平方是平方和，反向不变：
   \[
   m_\nu^2=m_{\bar\nu}^2
   \]

5. **非零环流的存在性**  
   常值 +1 环流是无散度且非零环流的最小见证。

## 5. 不能解释什么

本模块没有推出：

- 弱手征；
- 三味结构；
- PMNS 矩阵与混合角；
- CP 相位数值；
- 精确质量 eV 值；
- 截面；
- 完整弱相互作用拉氏量。

特别是：

\[
\text{轻子号在此是环流取向信号，还不是完整守恒流。}
\]

要升级成真正守恒量，还需要 hidden bundle 拓扑、Noether 流或非阿贝尔 holonomy 的进一步推导。

## 6. 编译状态

```bash
lake build ProjectionPhysics.Explorations.NeutralHiddenOscillation
```

结果：

- Build completed successfully
- 无 error
- 无 sorry / admit
- 仅有 Mathlib module 迁移警告与未用 section variable 警告

## 7. 文件与前置

- Lean：`ProjectionPhysics/Explorations/NeutralHiddenOscillation.lean`
- 前置页：`theory-neutrino-hidden-fiber.md`
- 关联页：`theory-neutrino-clean-path.md`
