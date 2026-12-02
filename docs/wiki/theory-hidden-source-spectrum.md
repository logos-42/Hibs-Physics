---
title: 隐源谱：味源从谱模读出
source: session
created: 2026-12-02
last_confirmed: 2026-12-02
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [source, spectrum, flavour, PMNS, formalization]
status: current
---

# 隐源谱：味源从谱模读出

## 目标

把 `HiddenSourceCoupling` 中仍作为输入的隐流 cycles 推进为紧致隐纤维谱模读出。

Lean：`ProjectionPhysics/Explorations/HiddenSourceSpectrum.lean`

## 已证

- `HiddenSourceSpectrum` 复用 `SpectralBasis` 的正交归一与 Parseval；
- `spectrumVibration` 把谱模写成隐振动；
- `reverseSpectrumVibration_mass`：反向谱模不改变质量平方；
- `spectralProjection_orthonormal`：谱正交推出源投影正交归一；
- `spectralCycles` / `spectralSourceData`：谱模读出为隐源数据；
- `spectralSourceData_row_unitary`：PMNS 行单位性由 Parseval 推出。

## 解释

源不再从外部给定，而是：

\[
source_\alpha \leftarrow mode_{r(\alpha)}
\]

于是：

\[
U_{\alpha i}=\langle source_\alpha,mode_i\rangle
\]

变成谱基之间的重叠读出。

## 边界

未推出真实 PMNS 角、CP、弱手征、截面；也未构造真实谱选择规则 \(r\)。

## 编译

`lake build ProjectionPhysics.Explorations.HiddenSourceSpectrum` 成功，无 sorry/admit。
