---
title: 离散速度判死：观察倾角需要连续层
source: session
created: 2026-12-02
last_confirmed: 2026-12-02
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [discrete-velocity, tilt, mass-ratio, continuum-limit, formalization]
status: current
---

# 离散速度判死：观察倾角需要连续层

## 1. 为什么做这个检查

观测质量比 \(3/100\) 在倾斜圆模型中等价于：

\[
\frac{w_x}{w_y}=\frac{79}{94}
\]

如果速度分量仍是整数 `SpaceVelocity`，则需要整数 \(a,b\)：

\[
\frac{a^2}{b^2}=\frac{79}{94}
\]

即：

\[
94a^2=79b^2
\]

本模块检验这条离散前提是否能精确承载观察倾角。

对应 Lean：`ProjectionPhysics/Explorations/DiscreteVelocityTiltCheck.lean`。

---

## 2. 已证定理

| 定理 | 内容 |
|---|---|
| `even_of_square_equation` | \(94a^2=79b^2\Rightarrow a,b\) 都是偶数 |
| `no_integer_square_ratio_79_94` | 该整数方程无非零解 |
| `no_integer_weight_ratio_79_94` | 不存在整数 \(a,b\) 使 \(a^2/b^2=79/94\) |
| `continuous_weight_ratio_79_94_realizable` | 存在实数速度精确实现该权重比 |

离散判死使用 mod 4 无限下降：

- 方程迫使 \(a,b\) 都偶；
- 除以 2 后得到更小解；
- 无限下降矛盾。

---

## 3. 连续实现

已构造实数速度：

\[
x=\sqrt{79/752},\quad
y=\sqrt{94/752},\quad
z=\sqrt{579/752},\quad
c=1
\]

满足：

\[
x^2+y^2+z^2=1
\]

以及：

\[
\frac{x^2/c^2}{y^2/c^2}=\frac{79}{94}
\]

---

## 4. 解释

这说明：

\[
\boxed{
\text{离散整数速度不能精确给观察倾角；连续实数速度可以。}
}
\]

这不是引入新本体，而是前提层定位：

- `SpaceVelocity c2 : Int` 是离散种子；
- 观察质量比需要连续/平均层；
- 前面的周期平均、倾斜投影、速度权重本来就在连续层工作。

所以当前体系应明确分层：

\[
\text{离散格点种子}
\rightarrow
\text{连续/平均读出}
\rightarrow
\text{质量比}
\]

---

## 5. 仍未推出

- 连续极限如何由离散种子极限得到；
- 为什么现实选 \(w_x/w_y=79/94\)；
- PMNS、CP、弱手征、截面。

---

## 6. 编译状态

```bash
lake build ProjectionPhysics.Explorations.DiscreteVelocityTiltCheck
```

结果：

- Build completed successfully
- 6371 jobs
- 无 error
- 无 sorry / admit

## 7. 文件与前置

- Lean：`ProjectionPhysics/Explorations/DiscreteVelocityTiltCheck.lean`
- 前置页：`theory-velocity-tilt-bridge.md`
- 关联页：`theory-space-light-speed.md`
