---
title: 平均权重桥：从周期运动到质量比
source: session
created: 2026-12-02
last_confirmed: 2026-12-02
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [averaging, weight, mass-ratio, neutrino, formalization]
status: current
---

# 平均权重桥：从周期运动到质量比

## 1. 目标

把上一轮的周期平均均方接到已有的 `gap_ratio` 定理。

模型：

\[
v_x(t)=A_x\cos(\omega t),\quad
v_y(t)=A_y\sin(\omega t),\quad
v_z(t)=B
\]

一周期平均权重：

\[
w_x=\frac{A_x^2/2}{c^2},\quad
w_y=\frac{A_y^2/2}{c^2},\quad
w_z=\frac{B^2}{c^2}
\]

对应 Lean：`ProjectionPhysics/Explorations/AveragedWeightBridge.lean`。

---

## 2. 已证定理

| 定理 | 内容 |
|---|---|
| `averaged_wx` | 平面 x 平均权重 |
| `averaged_wy` | 平面 y 平均权重 |
| `averaged_wz` | 法向平均权重 |
| `averagedWeights_sum_eq_one` | 若归一化成立，权重和为 1 |
| `circular_averaged_plane_weights_equal` | 圆形极限 \(A_x=A_y\) 给平面权重相等 |
| `averaged_gap_ratio` | 椭圆平均质量比公式 |
| `circular_averaged_gap_ratio_zero` | 圆形极限平面劈裂为 0 |
| `averaged_normal_splits` | 法向均方不同 → 法向能量分叉 |

---

## 3. 核心质量比公式

\[
\boxed{
\frac{E_y-E_x}{E_z-E_x}
=
\frac{(A_y^2-A_x^2)/2}{B^2-A_x^2/2}
}
\]

解释：

- 若 \(A_x=A_y\)，圆形平面运动，平面劈裂为 0；
- 若 \(A_y^2\) 略大于 \(A_x^2\)，则出现小的太阳质量差；
- 若 \(B^2\) 明显不同，则出现大的第三方向劈裂。

这就是“两近一远”的定量骨架。

---

## 4. 这不是拟合

本模块没有代入 \(0.03\)。

它只证明：

\[
\text{质量比}=\text{平面椭圆度}/\text{法向失配}
\]

具体 \(A_x,A_y,B\) 的来源仍是下一步任务。

---

## 5. 仍未推出

- 具体 \(A_x,A_y,B\)；
- 0.03；
- PMNS 角度；
- CP holonomy；
- 弱手征；
- 截面。

---

## 6. 编译状态

```bash
lake build ProjectionPhysics.Explorations.AveragedWeightBridge
```

结果：

- Build completed successfully
- 7165 jobs
- 无 error
- 无 sorry / admit

## 7. 文件与前置

- Lean：`ProjectionPhysics/Explorations/AveragedWeightBridge.lean`
- 前置页：`theory-planar-velocity-average.md`
- 关联页：`theory-velocity-weight-derivation.md`
