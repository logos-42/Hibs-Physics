---
title: 平面双子方向 / 法向方向权重桥
source: session
created: 2026-12-02
last_confirmed: 2026-12-02
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [plane-normal, sls1, pauli, neutrino, velocity-weights, formalization]
status: current
---

# 平面双子方向 / 法向方向权重桥

## 1. 线索汇总

本轮先系统搜寻仓库已有线索，结论如下：

| 线索 | 来源 | 可复用内容 |
|---|---|---|
| 空间三方向速度 | `SpaceLightSpeed.lean` SLS1 | `SpaceVelocity c2`，\(v_x^2+v_y^2+v_z^2=c^2\) |
| 三方向速度权重 | `VelocityWeightDerivation.lean` | \(w_i=v_i^2/c^2\)，和为 1，非负，接到 `gap_ratio` |
| 平面双子方向 | `PauliMathlib.lean` | `sigma1_sigma2_anticommute` |
| 法向由平面涌现 | `PauliMathlib.lean` / `SpaceLightSpeed.lean` | `sigma3_from_sigma12` / `normal_direction_emerges_from_plane` |
| 半角费米闭包 | `VibrationStatistics.lean` | `halfAngleHelix_fermionic`，4π 复原 |
| 紧致隐角/第三方向 | `SpiralLattice/Postulates.lean` P1 | radial divergence + hidden angle θ |
| 二部手性 | `SpiralLattice/Postulates.lean` / `GapTheorem.lean` | `Bipartite`，`energy_even` |

结论：

\[
\boxed{
\text{“平面 x/y + 法向 z”已经由 Clifford 代数给出；不需要新增本体。}
}
\]

---

## 2. 最干净下一步

既然：

- 权重已能从 SLS1 三方向速度推出；
- \(z\) 已能从 \(\sigma_1\sigma_2\) 涌现；
- \(x/y\) 已是反交换平面生成元；

那么最干净的形式化推进是：

\[
\boxed{
\text{把“平面/法向”代数结构与“速度权重”结构接起来。}
}
\]

对应 Lean：`ProjectionPhysics/Explorations/PlaneNormalWeightBridge.lean`。

---

## 3. 已证定理

| 定理 | 内容 |
|---|---|
| `plane_pair_anticommutes` | \(\sigma_1\sigma_2+\sigma_2\sigma_1=0\) |
| `normal_axis_from_plane_pair` | \(\sigma_3=(-i)\sigma_1\sigma_2\) |
| `plane_normal_algebra_is_existing` | 两者同时成立 |
| `equal_velocity_squares_equal_weights` | \(v_x^2=v_y^2\Rightarrow w_x=w_y\) |
| `different_velocity_squares_different_weights` | \(v_x^2\ne v_y^2\Rightarrow w_x\ne w_y\) |
| `planeSymmetricVelocity` | SLS1 中显式见证 \((2,2,1)\) |
| `planeSymmetricWeights_x_eq_y` | 该见证下 \(w_x=w_y\) |
| `planeSymmetricWeights_z_ne_x` | 该见证下 \(w_z\ne w_x\) |

---

## 4. 解释

这说明：

1. \(x,y\) 是平面双子方向，代数上反交换；
2. \(z\) 是平面乘积给出的法向，不是新本体；
3. 在 SLS1 中，允许两个平面方向速度平方相等，而法向不同；
4. 权重继承这一结构：
   \[
   w_x=w_y,\qquad w_z\ne w_x
   \]
   可以实现。

因此中微子的“两近一远”质量结构，有了一个**已有本体内的结构位置**：

\[
\boxed{
\text{近简并对}=\text{平面双子方向；分开方向}=\text{法向。}
}
\]

---

## 5. 仍未推出

本模块没有推出：

- 现实空间为什么取某个具体 \((v_x,v_y,v_z)\)；
- 0.03 数值；
- 三味与方向的最终对应；
- CP 相位；
- 弱手征；
- 截面。

这些是后续问题，不应伪装成本模块结论。

---

## 6. 编译状态

```bash
lake build ProjectionPhysics.Explorations.PlaneNormalWeightBridge
```

结果：

- Build completed successfully
- 6413 jobs
- 无 error
- 无 sorry / admit

## 7. 文件与前置

- Lean：`ProjectionPhysics/Explorations/PlaneNormalWeightBridge.lean`
- 前置页：`theory-velocity-weight-derivation.md`
- 关联页：`theory-space-light-speed.md`、`experiment-compact-fiber-spectrum.md`
