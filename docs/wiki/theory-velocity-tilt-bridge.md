---
title: 倾角与三方向速度权重桥
source: session
created: 2026-12-02
last_confirmed: 2026-12-02
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [velocity, tilt, weights, neutrino, mass-ratio, formalization]
status: current
---

# 倾角与三方向速度权重桥

## 1. 目标

上一轮把质量比化为单一倾角：

\[
\frac{\Delta_{21}}{\Delta_{31}}
=
\frac{\sin^2\phi}{5+2\sin^2\phi}
\]

本模块把 \(\phi\) 接回已有的 SLS1 三方向速度权重：

\[
\frac{w_x}{w_y}=\cos^2\phi
\]

\[
\sin^2\phi=1-\frac{w_x}{w_y}
\]

对应 Lean：`ProjectionPhysics/Explorations/VelocityTiltBridge.lean`。

---

## 2. 已证定理

| 定理 | 内容 |
|---|---|
| `tiltedWeights_wx` | \(w_x=\cos^2\phi/8\) |
| `tiltedWeights_wy` | \(w_y=1/8\) |
| `tiltedWeights_wz` | \(w_z=(6+\sin^2\phi)/8\) |
| `tiltedWeights_sum` | 三权重和为 1 |
| `weight_ratio_eq_cos_sq` | \(w_x/w_y=\cos^2\phi\) |
| `sin_sq_eq_one_sub_weight_ratio` | \(\sin^2\phi=1-w_x/w_y\) |
| `tilted_mass_ratio_weights` | \(\rho=(w_y-w_x)/(7w_y-2w_x)\) |
| `observed_ratio_gives_weight_ratio` | \(\rho=3/100\Rightarrow w_x/w_y=79/94\) |

---

## 3. 解释

倾角不再是一个孤立几何参数。它等价于已有速度权重的比值：

\[
\boxed{
\cos^2\phi=\frac{w_x}{w_y}
}
\]

质量比：

\[
\boxed{
\frac{\Delta_{21}}{\Delta_{31}}
=
\frac{w_y-w_x}{7w_y-2w_x}
}
\]

观察量级 \(3/100\) 对应：

\[
\boxed{
\frac{w_x}{w_y}=\frac{79}{94}
}
\]

也就是平面两方向速度平方接近，第三方向权重明显分开。

---

## 4. 这步的干净点

- 没有引入新本体；
- 没有调质量参数；
- 把倾角翻译回 SLS1 已有的三方向速度分量；
- 质量比现在只依赖已有速度权重比。

---

## 5. 仍未推出

- 为什么 \(w_x/w_y=79/94\)；
- PMNS、CP、弱手征、截面；
- 绝对质量尺度。

---

## 6. 编译状态

```bash
lake build ProjectionPhysics.Explorations.VelocityTiltBridge
```

结果：

- Build completed successfully
- 7181 jobs
- 无 error
- 无 sorry / admit

## 7. 文件与前置

- Lean：`ProjectionPhysics/Explorations/VelocityTiltBridge.lean`
- 前置页：`theory-tilted-mass-ratio.md`
- 关联页：`theory-velocity-weight-derivation.md`
