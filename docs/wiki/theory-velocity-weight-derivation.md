---
title: 从 SLS1 三方向速度推导谱权重
source: session
created: 2026-12-02
last_confirmed: 2026-12-02
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [velocity, sls1, neutrino, spectrum, weights, formalization]
status: current
---

# 从 SLS1 三方向速度推导谱权重

## 1. 结论

不需要新增本体。  
质量劈裂所需的三方向权重可以直接来自已有 SLS1：

\[
v_x^2+v_y^2+v_z^2=c^2
\]

定义：

\[
w_x=\frac{v_x^2}{c^2},\quad
w_y=\frac{v_y^2}{c^2},\quad
w_z=\frac{v_z^2}{c^2}
\]

则：

\[
w_x+w_y+w_z=1
\]

对应 Lean：`ProjectionPhysics/Explorations/VelocityWeightDerivation.lean`。

## 2. 与 Q_A 判死的关系

`QAWeightDerivation.lean` 已证：

\[
\text{纯 }Q_A\text{ 方差}\Rightarrow w_x=w_y=w_z
\]

所以 \(Q_A\) 不能单独给质量劈裂。

本模块换用已有 SLS1 的三方向速度分量：

- 不新增实体；
- 不新增规范群；
- 不调参；
- 只用已有的 `SpaceVelocity c2`。

方向权重从空间速度矢量的方向分解来。

## 3. 已证定理

| 定理 | 内容 |
|---|---|
| `speed_squared_real` | SLS1 的实数版 |
| `weightsFromSpaceVelocity` | 从速度分量构造权重 |
| `weightsFromSpaceVelocity_sum` | 三权重和为 1 |
| `weightsFromSpaceVelocity_nonneg` | 权重非负 |
| `weight_z_sub_x` / `weight_y_sub_x` | 权重差公式 |
| `velocity_gap_ratio` | 速度分量质量比公式 |
| `equal_velocity_squares_give_equal_energies` | 两方向速平方相等 → 无劈裂 |
| `equal_velocity_squares_triplet` | 三方向速平方相等 → 三重简并 |

## 4. 质量比公式

由已证 `gap_ratio` 接到 SLS1 权重：

\[
\frac{E_y-E_x}{E_z-E_x}
=
\frac{v_y^2-v_x^2}{v_z^2-v_x^2}
\]

所以中微子质量比不再是任意参数，而是空间三方向速度平方的差比。

观察上：

\[
\frac{\Delta m_{21}^2}{|\Delta m_{31}^2|}\approx0.03
\]

要求：

\[
v_y^2-v_x^2\ll v_z^2-v_x^2
\]

也就是说两个方向速度平方接近，第三方向分开。

---

## 5. 这是否新本体

不是。

它来自仓库已有对象：

- `SpaceLightSpeed.lean` 的 `SpaceVelocity c2`；
- SLS1 的三方向速度模固定；
- 现有谱验证中的能差公式。

新增的只是把已有速度分量用于权重。

## 6. 仍未推出

本模块没有选择具体 \((v_x,v_y,v_z)\)，也没有证明：

- 为什么现实空间取某个三方向分量；
- 为什么两个方向近简并；
- 三味与 x/y/z 的具体对应；
- CP 相位；
- 弱手征；
- 截面。

这些仍是下一层任务。

## 7. 编译状态

```bash
lake build ProjectionPhysics.Explorations.VelocityWeightDerivation
```

结果：

- Build completed successfully
- 6409 jobs
- 无 error
- 无 sorry / admit

## 8. 文件与前置

- Lean：`ProjectionPhysics/Explorations/VelocityWeightDerivation.lean`
- 前置页：`experiment-compact-fiber-spectrum.md`、`theory-compact-hidden-fiber-mode.md`
- 关联页：`theory-space-light-speed.md`
