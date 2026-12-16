---
title: 紧致截止到闭式容量上界：Ω 进入单点全息容量
source: session
created: 2026-12-16
last_confirmed: 2026-12-16
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [PES, holographic, compact-fiber, cutoff, capacity, formalization]
status: current
---

# 紧致截止到闭式容量上界：Ω 进入单点全息容量

## 1. 目标

上一轮得到紧致频率梯约束：

\[
(N-1)\frac{c}{2R}\le\Omega
\]

本轮把它化成显式层数界和宇宙容量界：

\[
\boxed{
N\le
\left\lfloor\frac{2R\Omega}{c}\right\rfloor+1
}
\]

新增 Lean：

`ProjectionPhysics/Explorations/PESHolographicCutoffCapacity.lean`

---

## 2. 定义紧致层数上界

定义：

\[
compactDepthBound(R,c,\Omega)
=
\left\lfloor\frac{2R\Omega}{c}\right\rfloor+1
\]

已证：若：

\[
compactFrequencyLadder(R,c,m_0,N)
\]

全落在截止 \(\Omega\) 内，且：

\[
0<c,\qquad 0<R,\qquad 0<N
\]

则：

\[
\boxed{
N\le compactDepthBound(R,c,\Omega)
}
\]

---

## 3. 闭式全息容量界

若同时存在：

\[
SignHolographicUniverse(L,d,N)
\]

则：

\[
\boxed{
L^d\le2^N\le
2^{\left\lfloor2R\Omega/c\right\rfloor+1}
}
\]

人话：

\[
\boxed{
\text{紧致半径、传播速度和截止频率直接决定单点最多能编码多少状态。}
}
\]

---

## 4. 超界判死

若：

\[
compactDepthBound(R,c,\Omega)<N
\]

则不存在满足截止的紧致频率梯：

\[
\boxed{
\neg\exists\text{ N 层紧致频率梯全落在 }\Omega\text{ 内}
}
\]

因此相应符号全息模型也不可能成立。

---

## 5. 具体数字

取：

\[
R=1,\qquad c=1,\qquad \Omega=\frac92
\]

则：

\[
compactDepthBound(1,1,9/2)
=
\left\lfloor9\right\rfloor+1
=
10
\]

所以任何该参数下的符号全息宇宙满足：

\[
\boxed{
L^d\le2^{10}=1024
}
\]

对应已证：

```lean
compactDepthBound_example
universe_card_le_1024_example
```

---

## 6. 这轮推进了什么

之前缺口：

\[
\Omega\text{ 的来源未知}
\]

本轮把 \(\Omega\) 正式推进到闭式容量公式：

\[
\boxed{
L^d\le2^{\left\lfloor2R\Omega/c\right\rfloor+1}
}
\]

这意味着即使 \(\Omega\) 仍是输入，也已经有明确可判死关系：

- 给定 \(R,c,\Omega\)，若宇宙格点数超过该上界，则当前“紧致频率梯 + 符号全息”模型死；
- 反过来，若要求编码某个宇宙 \(L^d\)，则需要足够的截止，使容量上界至少达到 \(L^d\)，即
\[
\left\lfloor2R\Omega/c\right\rfloor+1
\ge
\left\lceil\log_2(L^d)\right\rceil
\]

---

## 7. 仍然缺什么

本模块没有证明：

- 真实截止 \(\Omega\) 存在；
- \(\Omega\) 来自能量、质量或场源带宽；
- 真实系统使用紧致模梯；
- 真实宇宙格点数满足上述界；
- 真实全息编码存在。

所以剩余缺口是：

\[
\boxed{
\Omega\text{ 的动力学来源。}
}
\]

---

## 8. 下一步

下一步应攻：

\[
\boxed{
\Omega\sim\Omega(E_{\max},R,c)
}
\]

即：若物理存在最大可激发能量 \(E_{\max}\)，是否能从：

- 频率—能量关系；
- 紧致半径；
- 平均自由程/场强上限；

推出 \(\Omega\)。

如果不能，\(\Omega\) 必须登记为独立输入。

---

## 9. 编译

```bash
lake build ProjectionPhysics.Explorations.PESHolographicCutoffCapacity
```

结果：

- Build completed successfully
- 无 sorry / admit
