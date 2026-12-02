---
title: 椭圆扰动的半径来源
source: session
created: 2026-12-02
last_confirmed: 2026-12-02
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [elliptic, radius, perturbation, neutrino, mass-ratio, formalization]
status: current
---

# 椭圆扰动的半径来源

## 1. 目标

最低半角模给圆形基准：

\[
A^2=\frac{c^2}{4}
\]

因此平面质量劈裂为零。  
非零小劈裂必须来自椭圆扰动。

本模块把椭圆扰动写成：

\[
A_x^2=\omega^2R_x^2,\qquad A_y^2=\omega^2R_y^2
\]

共同 \(\omega\) 来自参考紧致半角模：

\[
\omega^2=\frac{c^2}{4R_0^2}
\]

对应 Lean：`ProjectionPhysics/Explorations/EllipticRadiusPerturbation.lean`。

---

## 2. 已证定理

| 定理 | 内容 |
|---|---|
| `refOmegaSq_eq` | 参考半角模 \(\omega^2=c^2/(4R_0^2)\) |
| `refOmegaSq_pos` | 参考频平方正 |
| `amp_sq_difference` | \(A_y^2-A_x^2=\omega^2(R_y^2-R_x^2)\) |
| `amp_sq_difference_half` | 最低模半径公式 |
| `radius_anisotropy_gives_splitting` | \(R_y^2\ne R_x^2\Rightarrow A_y^2\ne A_x^2\) |
| `gap_ratio_from_squares` | 以振幅平方写的质量比公式 |
| `elliptic_gap_ratio` | 椭圆质量比：分子来自半径各向异性 |
| `equal_radii_no_splitting` | \(R_y^2=R_x^2\Rightarrow E_y=E_x\) |
| `different_radii_splitting` | \(R_y^2\ne R_x^2\Rightarrow E_y\ne E_x\) |

---

## 3. 核心公式

\[
\boxed{
A_y^2-A_x^2
=
\frac{c^2}{4R_0^2}(R_y^2-R_x^2)
}
\]

因此：

\[
\boxed{
\frac{E_y-E_x}{E_z-E_x}
=
\frac{\omega^2(R_y^2-R_x^2)/2}
{c^2-A_x^2-A_y^2/2}
}
\]

这说明质量比分子有明确的几何来源：**平面半径各向异性**。

---

## 4. 解释

最低半角模给圆形基准，因此：

- 若 \(R_y=R_x\)，无椭圆扰动，无平面劈裂；
- 若 \(R_y\ne R_x\)，平面振幅平方不同，产生小质量差；
- 法向补偿继续提供有效分母。

所以质量层级现在有完整结构来源：

\[
\text{小质量差} \leftarrow \text{平面半径各向异性}
\]

\[
\text{大质量差} \leftarrow \text{法向补偿失配}
\]

---

## 5. 仍未推出

- 为什么 \(R_x,R_y\) 取某个具体值；
- 0.03；
- PMNS、CP、弱手征、截面。

---

## 6. 编译状态

```bash
lake build ProjectionPhysics.Explorations.EllipticRadiusPerturbation
```

结果：

- Build completed successfully
- 7175 jobs
- 无 error
- 无 sorry / admit

## 7. 文件与前置

- Lean：`ProjectionPhysics/Explorations/EllipticRadiusPerturbation.lean`
- 前置页：`theory-compact-plane-amplitude.md`
- 关联页：`theory-normal-compensation-average.md`
