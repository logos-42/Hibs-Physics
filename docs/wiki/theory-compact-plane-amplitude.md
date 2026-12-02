---
title: 紧致半角模给平面轨道幅值
source: session
created: 2026-12-02
last_confirmed: 2026-12-02
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [compact-mode, half-angle, amplitude, neutrino, mass-ratio, formalization]
status: current
---

# 紧致半角模给平面轨道幅值

## 1. 目标

把紧致半角模的量化波数接到平面速度振幅。

紧致半角模最低奇数绕数 \(m=1\) 给：

\[
k=\frac{1}{2R}
\]

若相位载体满足：

\[
\omega=ck
\]

则圆周轨道速度幅值平方：

\[
A^2=\omega^2R^2=c^2k^2R^2
\]

最低模得到：

\[
\boxed{
A^2=\frac{c^2}{4}
}
\]

对应 Lean：`ProjectionPhysics/Explorations/CompactPlaneAmplitude.lean`。

---

## 2. 已证定理

| 定理 | 内容 |
|---|---|
| `orbitalSpeedSq` | 定义 \(A^2=\omega^2R^2=c^2k^2R^2\) |
| `orbitalSpeedSq_odd` | 奇数绕数给 \(A^2=c^2(n+1/2)^2\) |
| `orbitalSpeedSq_half` | 最低半角模给 \(A^2=c^2/4\) |
| `lowest_mode_denominator` | 最低模分母 \(=5c^2/8\) |
| `lowest_mode_denominator_ne_zero` | 分母非零 |
| `lowest_mode_gap_zero` | 最低模圆形基准质量劈裂为 0 |

---

## 3. 解释

这一步说明：最低半角模本身给的是**圆形基准**。

因此它不是直接给出质量劈裂，而是给出：

\[
\boxed{
A_x^2=A_y^2=c^2/4
}
\]

圆形基准下：

\[
E_y-E_x=0
\]

所以非零中微子质量差必须来自：

1. 平面圆形基准被椭圆扰动；
2. 法向分量做相位补偿；
3. 有效分母由周期平均给出。

这让“椭圆度是小参数”的结构来源更清楚：它不是任意输入，而是对最低半角模圆形基准的扰动。

---

## 4. 与质量比链的连接

已有有效质量比：

\[
\frac{E_y-E_x}{E_z-E_x}
=
\frac{(A_y^2-A_x^2)/2}{c^2-A_x^2-A_y^2/2}
\]

最低半角模给：

\[
A_x^2=A_y^2=\frac{c^2}{4}
\]

所以分子为零，分母为：

\[
\frac{5c^2}{8}
\]

于是最低模本身不劈裂；劈裂只能由扰动产生。

---

## 5. 仍未推出

- 椭圆扰动的具体来源；
- \(A_y^2-A_x^2\) 的数值；
- 0.03；
- PMNS、CP、弱手征、截面。

---

## 6. 编译状态

```bash
lake build ProjectionPhysics.Explorations.CompactPlaneAmplitude
```

结果：

- Build completed successfully
- 7173 jobs
- 无 error
- 无 sorry / admit

## 7. 文件与前置

- Lean：`ProjectionPhysics/Explorations/CompactPlaneAmplitude.lean`
- 前置页：`theory-normal-compensation-average.md`
- 关联页：`theory-compact-hidden-fiber-mode.md`
