---
title: 平面/法向阶梯：x/y 对称与 z 分叉的形式化
source: session
created: 2026-12-02
last_confirmed: 2026-12-02
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [plane-normal, Clifford, SLS1, neutrino, spectrum, formalization]
status: current
---

# 平面/法向阶梯：x/y 对称与 z 分叉的形式化

## 1. 目标

按清理后的干净待办推进三件事：

1. \(x/y\) 平面双子方向可交换对称；
2. \(z\) 是 Clifford 法向，不是平面方向；
3. 方向到质量能量的映射在平面简并、法向劈裂下成立。

对应 Lean：`ProjectionPhysics/Explorations/PlaneNormalLadder.lean`。

## 2. 已证内容

### 平面交换

定义 `swapPlaneXY`：交换 `SpaceVelocity` 的 x/y 分量、保持 z。

已证：

- `swapPlaneXY_involutive`
- `weights_swapPlaneXY`
- `energyX_swapPlaneXY_eq_energyY`
- `energyY_swapPlaneXY_eq_energyX`

因此平面双子方向是可交换对称的，权重与能量 X/Y 同步交换。

---

### 法向不是平面方向

已证：

- `sigma3_ne_sigma1`
- `sigma3_ne_sigma2`
- `normal_axis_clifford_signature`

即：

\[
\sigma_3\ne\sigma_1,\qquad \sigma_3\ne\sigma_2
\]

并且：

\[
\sigma_3=(-i)\sigma_1\sigma_2
\]

所以 z 是平面运动乘积给出的法向，不是平面方向。

---

### 方向→质量能量映射

定义结构方向：

```lean
PlaneNormalDirection := planeX | planeY | normal
```

并定义：

```lean
energyAt w l
  | planeX => energyX w l
  | planeY => energyY w l
  | normal => energyZ w l
```

已证：

- `plane_directions_degenerate`：  
  \(v_x^2=v_y^2\Rightarrow E_x=E_y\)

- `normal_direction_splits`：  
  \(v_z^2\ne v_x^2\) 且 \(\lambda_1\ne\lambda_0\)  
  \(\Rightarrow E_z\ne E_x\)

---

## 3. 与旧待办的关系

本模块完成：

- C1 的一部分：平面双子方向可交换对称；
- C2 的一部分：法向方向在 Clifford 上区别于平面；
- C3 的一部分：方向→质量能量映射。

本模块未完成：

- C4 味映射；
- C5 CP holonomy；
- C6 弱顶点选择；
- 具体 \(v_i\) 数值、0.03、PMNS 角、截面。

这些都显式留在边界，不伪装成已推出。

---

## 4. 编译状态

```bash
lake build ProjectionPhysics.Explorations.PlaneNormalLadder
```

结果：

- Build completed successfully
- 6415 jobs
- 无 error
- 无 sorry / admit

## 5. 文件与前置

- Lean：`ProjectionPhysics/Explorations/PlaneNormalLadder.lean`
- 前置页：`theory-plane-normal-weight-bridge.md`
- 关联页：`theory-velocity-weight-derivation.md`
