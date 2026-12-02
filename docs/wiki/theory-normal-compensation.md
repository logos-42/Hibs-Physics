---
title: 法向补偿：逐点恒速下非零劈裂的必要条件
source: session
created: 2026-12-02
last_confirmed: 2026-12-02
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [normal-compensation, SLS1, neutrino, mass-ratio, formalization]
status: current
---

# 法向补偿：逐点恒速下非零劈裂的必要条件

## 1. 目标

上一轮判死：

\[
\text{严格逐点恒速}+\text{常量法向}\Rightarrow A_x^2=A_y^2
\]

因此平面劈裂为 0。

本轮把法向分量改成由逐点恒速反解出的相位函数：

\[
B(t)^2
=
c^2
-
(A_x\cos\omega t)^2
-
(A_y\sin\omega t)^2
\]

对应 Lean：`ProjectionPhysics/Explorations/NormalCompensation.lean`。

---

## 2. 已证定理

| 定理 | 内容 |
|---|---|
| `pointwise_speed_with_normalSq` | 平面两分量 + 法向补偿逐点等于 \(c^2\) |
| `normalSq_zero` | \(B(0)^2=c^2-A_x^2\) |
| `normalSq_quarter` | \(B(T/4)^2=c^2-A_y^2\) |
| `normalSq_const_of_equal_squares` | \(A_x^2=A_y^2\Rightarrow B(t)^2\) 恒定 |
| `normalSq_not_const_of_unequal_squares` | \(A_x^2\ne A_y^2\Rightarrow B(t)^2\) 必变 |
| `normalSq_endpoint_compensation` | \(B_q^2-B_0^2=A_x^2-A_y^2\) |
| `normalSq_nonneg` | \(c^2\) 支配平面振幅平方时，\(B(t)^2\ge0\) |
| `compensatedDenominator_endpoint_difference` | gap_ratio 分母随相位补偿同样差值 |
| `compensatedDenominator_circle` | 圆形极限分母为 \(c^2-3A^2/2\) |

---

## 3. 解释

严格逐点恒速并不必然杀死非零劈裂；它杀死的是：

\[
\boxed{
\text{常量法向}+\text{椭圆平面运动}
}
\]

若法向随相位补偿：

\[
B(t)^2=c^2-(A_x\cos\omega t)^2-(A_y\sin\omega t)^2
\]

则：

- 圆形 \(A_x=A_y\)：\(B(t)^2\) 恒定；
- 椭圆 \(A_x\ne A_y\)：\(B(t)^2\) 必随相位变化；
- 端点差值满足：
  \[
  B_q^2-B_0^2=A_x^2-A_y^2
  \]

这说明椭圆度不是凭空出现，而是由法向补偿吸收。

---

## 4. 与质量比的连接

已有质量比公式的分母是：

\[
B^2-\frac{A_x^2}{2}
\]

把常量 \(B^2\) 替换为相位补偿后的 \(B(t)^2\)，得到：

\[
D(t)
=
B(t)^2-\frac{A_x^2}{2}
\]

并证明：

\[
D(T/4)-D(0)=A_x^2-A_y^2
\]

因此质量比的分母也随法向补偿同步变化。

---

## 5. 仍未推出

- 具体 \(A_x,A_y,c\)；
- 0.03；
- \(B(t)\) 的动力学方程，当前只是由恒速约束反解；
- PMNS、CP、弱手征、截面。

---

## 6. 编译状态

```bash
lake build ProjectionPhysics.Explorations.NormalCompensation
```

结果：

- Build completed successfully
- 7169 jobs
- 无 error
- 无 sorry / admit

## 7. 文件与前置

- Lean：`ProjectionPhysics/Explorations/NormalCompensation.lean`
- 前置页：`theory-strict-speed-boundary.md`
- 关联页：`theory-averaged-weight-bridge.md`
