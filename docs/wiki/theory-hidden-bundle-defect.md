---
title: 隐纤维缺陷：纯规范与单边缺陷
source: session
created: 2026-12-02
last_confirmed: 2026-12-02
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [holonomy, defect, CP, neutrino, formalization]
status: current
---

# 隐纤维缺陷：纯规范与单边缺陷

## 目标

构造最小 hidden bundle defect 代数骨架：纯规范闭合路径 holonomy 为 1；单边缺陷给非平凡 plaquette holonomy。

Lean：`ProjectionPhysics/Explorations/HiddenBundleDefect.lean`

## 已证

- `plaquetteHolonomy`：方形四边 holonomy；
- `pureGaugeEdges`：纯规范边相位；
- `plaquetteHolonomy_pureGauge_one`：纯规范闭合 holonomy 为 1；
- `oneDefectEdges`：三边为 1、一边为缺陷相位；
- `plaquetteHolonomy_oneDefect`：缺陷 holonomy 等于缺陷相位；
- `not_isPureGaugeEdgePhase_of_plaquetteHolonomy_ne_one`：非 1 holonomy 不能由纯规范生成；
- `cp_nonzero_requires_plaquetteHolonomy_ne_one`：CP 非零要求 plaquette 非平凡。

## 结论

\[
\boxed{
\text{纯规范 holonomy}=1
}
\]

\[
\boxed{
\text{单边缺陷}
\Rightarrow
\text{plaquette holonomy}\ne1
\Rightarrow
\text{非平凡相位结构}
}
\]

这是 CP 必要条件的代数实现。

## 边界

未构造真实 hidden bundle 拓扑，未给物理缺陷源，未推出 \(\delta_{CP}\) 数值。

## 编译

`lake build ProjectionPhysics.Explorations.HiddenBundleDefect` 成功，无 sorry/admit。
