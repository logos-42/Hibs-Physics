---
title: 倾斜圆投影：椭圆半径各向异性的几何来源
source: session
created: 2026-12-02
last_confirmed: 2026-12-02
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [tilt, projection, ellipse, radius-anisotropy, neutrino, formalization]
status: current
---

# 倾斜圆投影：椭圆半径各向异性的几何来源

## 1. 目标

上一轮把质量比分子接到半径各向异性：

\[
A_y^2-A_x^2=\omega^2(R_y^2-R_x^2)
\]

本模块回答 \(R_y^2-R_x^2\) 的几何来源。

仓库已有：

- 螺旋 xy 投影是圆；
- Clifford 中 \(\sigma_1,\sigma_2\) 代数对称，不能单独给 x/y 半径差。

因此最干净的非新本体来源是：

\[
\boxed{
同一个圆在倾斜平面上的投影给出椭圆。
}
\]

对应 Lean：`ProjectionPhysics/Explorations/TiltedCircleProjection.lean`。

---

## 2. 模型

取参考圆半径 \(R_0\)、倾角 \(\phi\)：

\[
R_y=R_0,\qquad R_x=R_0\cos\phi
\]

于是：

\[
R_y^2-R_x^2=R_0^2\sin^2\phi
\]

最低半角参考模：

\[
\omega^2=\frac{c^2}{4R_0^2}
\]

所以：

\[
\boxed{
A_y^2-A_x^2
=
\frac{c^2}{4}\sin^2\phi
}
\]

质量比分子：

\[
\boxed{
\frac{A_y^2-A_x^2}{2}
=
\frac{c^2}{8}\sin^2\phi
}
\]

---

## 3. 已证定理

| 定理 | 内容 |
|---|---|
| `tilted_projection_equation` | 倾斜投影满足椭圆方程 |
| `tilted_radius_sq_difference` | \(R_y^2-R_x^2=R_0^2\sin^2\phi\) |
| `tilted_amp_sq_difference` | \(A_y^2-A_x^2=(c^2/4)\sin^2\phi\) |
| `zero_tilt_no_radius_difference` | \(\phi=0\Rightarrow R_y^2=R_x^2\) |
| `zero_tilt_no_splitting` | \(\phi=0\Rightarrow E_y=E_x\) |
| `nonzero_tilt_gives_radius_difference` | \(\sin\phi\ne0\Rightarrow R_y^2\ne R_x^2\) |
| `nonzero_tilt_gives_amp_difference` | \(\sin\phi\ne0\Rightarrow A_y^2\ne A_x^2\) |
| `tilted_gap_ratio_numerator` | 质量比分子 \(=c^2\sin^2\phi/8\) |

---

## 4. 解释

现在完整结构是：

\[
\text{同一圆纤维倾斜}
\rightarrow
R_y^2-R_x^2
\rightarrow
A_y^2-A_x^2
\rightarrow
\text{质量比分子}
\]

加上法向补偿：

\[
\frac{\Delta_{21}}{\Delta_{31}}
=
\frac{c^2\sin^2\phi/8}
{c^2-A_x^2-A_y^2/2}
\]

所以：

- \(\phi=0\)：无倾角，圆形，零劈裂；
- \(\phi\ne0\)：倾斜投影，椭圆，非零小劈裂；
- 小质量差来自小倾角 \(\sin^2\phi\)。

---

## 5. 仍未推出

- 为什么 \(\phi\) 取具体值；
- 0.03；
- PMNS、CP、弱手征、截面。

---

## 6. 编译状态

```bash
lake build ProjectionPhysics.Explorations.TiltedCircleProjection
```

结果：

- Build completed successfully
- 7177 jobs
- 无 error
- 无 sorry / admit

## 7. 文件与前置

- Lean：`ProjectionPhysics/Explorations/TiltedCircleProjection.lean`
- 前置页：`theory-elliptic-radius-perturbation.md`
- 关联页：`theory-compact-plane-amplitude.md`
