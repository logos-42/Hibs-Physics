---
title: 质量尺度桥：gap 与半角模
source: session
created: 2026-12-02
last_confirmed: 2026-12-02
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [mass-scale, gap, compact-mode, neutrino, formalization]
status: current
---

# 质量尺度桥：gap 与半角模

## 目标

把结构质量谱接到最小绝对尺度接口：半角模给 \(\omega^2=c^2/(4R^2)\)，gap 给 \(\Delta=2g^2/a\)，证明共同尺度在质量比中相消。

Lean：`ProjectionPhysics/Explorations/MassScaleBridge.lean`

## 已证

- `ScaleData`：`R,c,g,a` 为正；
- `omegaSq_half_angle`：\(\omega^2(R,c,1)=c^2/(4R^2)\)；
- `gap = 2g^2/a`，`gap_pos`；
- `structuralMassSq = \omega^2\cdot\|u\|^2`；
- `physicalMassSq = gap \cdot structuralMassSq`；
- `physicalMassSq_ratio`：共同 gap 在质量比中相消；
- `physicalMassSq_ratio_same_amplitude`：同幅时质量比等于频平方比；
- `halfAngle_ratio_scale_free`：半角模与其他模的比值与 gap 无关。

## 结论

\[
\boxed{
m^2=\Delta\cdot \omega^2\cdot\|u\|^2
}
\]

\[
\boxed{
m_i^2/m_j^2
=
(\omega_i^2\|u_i\|^2)/(\omega_j^2\|u_j\|^2)
}
\]

这是绝对尺度接口，不是 eV 数值推导。

## 边界

未推出 \(g,a,R,c\) 的物理值；未引入 \(\hbar\)；未做量纲还原；未推出 eV/MeV/GeV 质量。

## 编译

`lake build ProjectionPhysics.Explorations.MassScaleBridge` 成功，无 sorry/admit。
