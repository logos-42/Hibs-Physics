---
title: 法向补偿的周期平均与有效质量比分母
source: session
created: 2026-12-02
last_confirmed: 2026-12-02
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [normal-compensation, averaging, mass-ratio, neutrino, formalization]
status: current
---

# 法向补偿的周期平均与有效质量比分母

## 1. 目标

把逐点法向补偿：

\[
B(t)^2=c^2-(A_x\cos\omega t)^2-(A_y\sin\omega t)^2
\]

做一周期平均，得到真正可代入质量比的有效分母。

对应 Lean：`ProjectionPhysics/Explorations/NormalCompensationAverage.lean`。

---

## 2. 已证定理

| 定理 | 内容 |
|---|---|
| `integral_cos_sq_full` | cos² 分量一周期积分 |
| `integral_sin_sq_full` | sin² 分量一周期积分 |
| `normalSq_average` | \(\langle B^2\rangle=c^2-A_x^2/2-A_y^2/2\) |
| `effectiveNormalSq` | 有效法向平方定义 |
| `effectiveDenominator_eq` | 有效分母 \(=c^2-A_x^2-A_y^2/2\) |
| `effectiveWeights_sum` | 有效权重和为 1 |
| `effective_gap_ratio` | 有效质量比公式 |
| `effective_gap_ratio_circle` | 圆形极限质量比为 0 |

---

## 3. 核心结果

有效法向平方：

\[
\boxed{
\langle B^2\rangle=c^2-\frac{A_x^2}{2}-\frac{A_y^2}{2}
}
\]

有效质量比分母：

\[
\boxed{
\langle B^2\rangle-\frac{A_x^2}{2}
=
c^2-A_x^2-\frac{A_y^2}{2}
}
\]

有效质量比：

\[
\boxed{
\frac{E_y-E_x}{E_z-E_x}
=
\frac{(A_y^2-A_x^2)/2}{c^2-A_x^2-A_y^2/2}
}
\]

圆形极限 \(A_x=A_y\) 下：

\[
E_y=E_x
\]

---

## 4. 解释

这一步把法向补偿从“逐点约束”升级为“平均质量读出”。

- 平面椭圆度给分子；
- 法向补偿后的有效分母给大气尺度；
- 圆形极限给零平面劈裂；
- 非零小劈裂来自 \(A_y^2-A_x^2\) 的小椭圆度。

---

## 5. 仍未推出

- 具体 \(A_x,A_y,c\)；
- 0.03；
- PMNS 角度；
- CP holonomy；
- 弱手征；
- 截面。

---

## 6. 编译状态

```bash
lake build ProjectionPhysics.Explorations.NormalCompensationAverage
```

结果：

- Build completed successfully
- 7171 jobs
- 无 error
- 无 sorry / admit

## 7. 文件与前置

- Lean：`ProjectionPhysics/Explorations/NormalCompensationAverage.lean`
- 前置页：`theory-normal-compensation.md`
- 关联页：`theory-averaged-weight-bridge.md`
