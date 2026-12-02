---
title: 平面速度的时间平均：x/y 近对称的形式化
source: session
created: 2026-12-02
last_confirmed: 2026-12-02
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [plane, velocity, averaging, neutrino, Clifford, formalization]
status: current
---

# 平面速度的时间平均：x/y 近对称的形式化

## 1. 要证明的干净待办

上一轮清理后，下一步不是拟合质量比，而是证明平面 x/y 双子方向为什么近对称。

最干净的模型是平面圆周/螺旋运动：

\[
v_x(t)=A\cos(\omega t),\qquad
v_y(t)=A\sin(\omega t)
\]

在一周期

\[
T=\frac{2\pi}{\omega}
\]

上证明：

\[
\langle v_x^2\rangle=\langle v_y^2\rangle=\frac{A^2}{2}
\]

对应 Lean：`ProjectionPhysics/Explorations/PlanarVelocityAverage.lean`。

---

## 2. 已证定理

| 定理 | 内容 |
|---|---|
| `period_ne_zero` | \(2\pi/\omega\ne0\) |
| `meanSquare_const` | 常值 \(B\) 的均方是 \(B^2\) |
| `meanSquare_cos` | \(A\cos(\omega t)\) 的均方是 \(A^2/2\) |
| `meanSquare_sin` | \(A\sin(\omega t)\) 的均方是 \(A^2/2\) |
| `planar_mean_square_equality` | 平面 x/y 均方相等 |
| `normal_mean_square_splits` | 常量法向 \(B^2\ne A^2/2\) 时法向分叉 |
| `planar_mean_weight_equality` | 同除以 \(c^2\) 后平面权重仍相等 |

---

## 3. 解释

这一步把“平面双子方向近对称”从瞬时假设变成平均定理：

\[
\boxed{
\text{圆周/螺旋平面运动自动给 } \langle v_x^2\rangle=\langle v_y^2\rangle
}
\]

而法向分量若是常量 \(B\)，则：

\[
\langle v_z^2\rangle=B^2
\]

只要：

\[
B^2\ne A^2/2
\]

就给出：

\[
\boxed{
\text{两近一远}
}
\]

这正是中微子质量比结构所需的本体来源。

---

## 4. 与已有链的连接

- `SpaceLightSpeed.lean`：SLS1 三方向速度；
- `PauliMathlib.lean`：平面双子方向反交换、法向由平面涌现；
- `VelocityWeightDerivation.lean`：\(w_i=v_i^2/c^2\)；
- `PlaneNormalLadder.lean`：平面交换与方向→质量能量映射；
- 本模块：给 \(x/y\) 速度平方的周期平均相等。

所以：

\[
w_x^{\rm avg}=w_y^{\rm avg}
\]

而：

\[
w_z^{\rm avg}\ne w_x^{\rm avg}
\]

只要法向幅值不同。

---

## 5. 仍未推出

本模块没有推出：

- 具体 \(A,B\)；
- 0.03；
- PMNS 角度；
- CP holonomy；
- 弱手征；
- 截面。

这些仍是后续任务。

## 6. 编译状态

```bash
lake build ProjectionPhysics.Explorations.PlanarVelocityAverage
```

结果：

- Build completed successfully
- 7155 jobs
- 无 error
- 无 sorry / admit

## 7. 文件与前置

- Lean：`ProjectionPhysics/Explorations/PlanarVelocityAverage.lean`
- 前置页：`theory-plane-normal-ladder.md`
- 关联页：`theory-velocity-weight-derivation.md`
