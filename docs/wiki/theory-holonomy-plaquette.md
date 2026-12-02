---
title: Holonomy plaquette：CP 的必要条件
source: session
created: 2026-12-02
last_confirmed: 2026-12-02
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [CP, holonomy, plaquette, Jarlskog, formalization]
status: current
---

# Holonomy plaquette：CP 的必要条件

## 目标

把 CP 的必要条件从“相位不可分解”推进到四指标 plaquette phase 判据。

Lean：`ProjectionPhysics/Explorations/HolonomyPlaquette.lean`

## 已证

加法角形式：

\[
\kappa_{abij}=\theta_{ai}+\theta_{bj}-\theta_{aj}-\theta_{bi}
\]

若相位可分解：

\[
\theta_{ai}=r_a+s_i
\]

则：

```lean
plaquettePhase_eq_zero_of_additiveFactorizable
not_additiveFactorizable_of_plaquettePhase_ne_zero
```

复数 phase 形式：

\[
P_{abij}=\theta_{ai}\theta_{bj}\overline{\theta_{aj}}\overline{\theta_{bi}}
\]

证明：

- `plaquetteHolonomy_eq_one_of_factorizable`
- `plaquetteDefect_eq_zero_of_factorizable`
- `not_factorizable_of_plaquetteDefect_ne_zero`

接到 Jarlskog：

- `jarlskog_eq_zero_of_plaquetteHolonomy_one`
- `cp_nonzero_requires_plaquetteDefect_ne_zero`

## 结论

\[
\boxed{
CP\ne0 \Rightarrow plaquette\ defect\ne0
}
\]

即 CP 需要不可分解的四边 phase，不是任意行列重定义相位。

## 边界

未构造非平凡 holonomy defect；未推出 \(\delta_{CP}\) 数值；未证明角形式与复数形式经 `exp/arg` 的模 \(2\pi\) 对应。

## 编译

`lake build ProjectionPhysics.Explorations.HolonomyPlaquette` 成功，无 sorry/admit。
