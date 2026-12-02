---
title: 逐点恒速判死与法向补偿
source: session
created: 2026-12-02
last_confirmed: 2026-12-02
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [SLS1, constant-speed, boundary, neutrino, formalization]
status: current
---

# 逐点恒速判死与法向补偿

## 1. 要检验的前提

上一轮得到质量比公式：

\[
\frac{E_y-E_x}{E_z-E_x}
=
\frac{(A_y^2-A_x^2)/2}{B^2-A_x^2/2}
\]

下一步不是拟合 0.03，而是问：\(A_y^2-A_x^2\) 能不能来自 SLS1？

本模块证明一个关键判死：

\[
\boxed{
\text{严格逐点恒速}+\text{常量法向}\Rightarrow A_x^2=A_y^2
}
\]

因此它不能给非零平面劈裂。

对应 Lean：`ProjectionPhysics/Explorations/StrictSpeedBoundary.lean`。

---

## 2. 证明结构

取平面运动：

\[
v_x(t)=A_x\cos(\omega t),\quad v_y(t)=A_y\sin(\omega t)
\]

法向为常量 \(B\)。

若逐点总速恒定：

\[
v_x(t)^2+v_y(t)^2+B^2=c^2
\]

在 \(t=0\) 得：

\[
A_x^2+B^2=c^2
\]

在四分之一周期 \(t=\pi/(2\omega)\) 得：

\[
A_y^2+B^2=c^2
\]

所以：

\[
A_x^2=A_y^2
\]

于是平均质量比公式的分子为零。

---

## 3. 已证定理

| 定理 | 内容 |
|---|---|
| `omega_mul_quarter` | \(\omega\cdot(\pi/(2\omega))=\pi/2\) |
| `equal_x_y_sq_of_strict_constant_speed` | 严格恒速 + 常量法向 ⇒ \(A_x^2=A_y^2\) |
| `strict_constant_speed_zero_plane_ratio` | 严格恒速 ⇒ 平面质量比为 0 |
| `normal_square_compensation` | 法向补偿公式 \(B_q^2-B_0^2=A_x^2-A_y^2\) |
| `ellipticity_forces_normal_variation` | 椭圆度非零 ⇒ 法向平方必须变化 |

---

## 4. 解释

这个判死不是说模型失败，而是说明：

\[
\boxed{
\text{若要非零小质量差，必须允许法向分量随相位补偿。}
}
\]

也就是说，不能同时坚持：

1. 逐点总速严格恒定；
2. 法向分量常量；
3. 平面运动椭圆；
4. 非零平面质量劈裂。

至少一项要改。

最干净的改法是第 2 项：

\[
B\mapsto B(t)
\]

并令：

\[
B_q^2-B_0^2=A_x^2-A_y^2
\]

这样平面椭圆度由法向变化补偿，总速仍可逐点恒定。

---

## 5. 与已有链的连接

- `PlanarVelocityAverage`：给平面均方；
- `AveragedWeightBridge`：给质量比公式；
- 本模块：指出常量法向路线被 SLS1 判死，下一层应转入 \(B(t)\) 法向补偿。

---

## 6. 仍未推出

本模块没有推出：

- 具体 \(B(t)\)；
- 0.03；
- 相位平均的法向平方；
- PMNS、CP、弱手征、截面。

---

## 7. 编译状态

```bash
lake build ProjectionPhysics.Explorations.StrictSpeedBoundary
```

结果：

- Build completed successfully
- 7167 jobs
- 无 error
- 无 sorry / admit

## 8. 文件与前置

- Lean：`ProjectionPhysics/Explorations/StrictSpeedBoundary.lean`
- 前置页：`theory-averaged-weight-bridge.md`
- 关联页：`theory-planar-velocity-average.md`
