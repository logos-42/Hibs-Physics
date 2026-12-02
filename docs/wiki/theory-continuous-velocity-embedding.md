---
title: 连续速度嵌入：离散种子到平均读出
source: session
created: 2026-12-02
last_confirmed: 2026-12-02
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [velocity, continuum, embedding, neutrino, formalization]
status: current
---

# 连续速度嵌入：离散种子到平均读出

## 1. 目标

离散整数速度不能精确实现：

\[
w_x/w_y=79/94
\]

但连续实数速度可以。  
本模块把连续速度读出层形式化：

- `RealSpaceVelocity c`：实数三方向速度；
- 离散 `SpaceVelocity` 嵌入连续层；
- 连续权重 \(w_i=v_i^2/c^2\)；
- 质量比接回已有 `gap_ratio`。

对应 Lean：`ProjectionPhysics/Explorations/ContinuousVelocityEmbedding.lean`。

---

## 2. 已证定理

| 定理 | 内容 |
|---|---|
| `embedSpaceVelocity` | 离散整数速度嵌入为实数速度，\(c=\sqrt{c^2_{\mathbb Z}}\) |
| `realVelocityWeights` | 连续权重 \(w_i=v_i^2/c^2\) |
| `realWeights_sum` | 三权重和为 1 |
| `realWeights_nonneg` | 权重非负 |
| `realWeights_z_sub_x` | \(w_z-w_x=(v_z^2-v_x^2)/c^2\) |
| `realWeights_y_sub_x` | \(w_y-w_x=(v_y^2-v_x^2)/c^2\) |
| `realVelocity_gap_ratio` | 连续质量比公式 |
| `observedContinuousVelocity` | 显式实现 \(w_x/w_y=79/94\) |
| `embedPackage` | 离散种子 + 连续读出打包 |

---

## 3. 解释

这一步不是新增本体，而是前提分层：

\[
\boxed{
\text{离散整数速度}=种子层
}
\]

\[
\boxed{
\text{连续实数速度}=观察读出层
}
\]

观察质量比不属于离散层，而属于连续/平均层。

离散层给拓扑/量化种子；连续层给角度、倾斜和质量比。

---

## 4. 当前质量比链

连续速度仍给：

\[
\frac{E_y-E_x}{E_z-E_x}
=
\frac{v_y^2-v_x^2}{v_z^2-v_x^2}
\]

并显式实现：

\[
\frac{w_x}{w_y}=\frac{79}{94}
\]

对应观察量级 \(3/100\)。

但仍未推出为什么现实取该速度比。

---

## 5. 仍未推出

- 离散种子如何极限到连续速度；
- 为什么现实取 \(w_x/w_y=79/94\)；
- 三味嵌入；
- CP holonomy；
- 弱手征；
- 截面。

---

## 6. 编译状态

```bash
lake build ProjectionPhysics.Explorations.ContinuousVelocityEmbedding
```

结果：

- Build completed successfully
- 6411 jobs
- 无 error
- 无 sorry / admit

## 7. 文件与前置

- Lean：`ProjectionPhysics/Explorations/ContinuousVelocityEmbedding.lean`
- 前置页：`theory-discrete-velocity-tilt-check.md`
- 关联页：`theory-velocity-weight-derivation.md`
