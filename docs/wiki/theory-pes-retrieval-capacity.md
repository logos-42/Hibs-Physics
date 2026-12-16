---
title: 检索维度的可观测容量下界：2^n ≤ 3^d
source: session
created: 2026-12-16
last_confirmed: 2026-12-16
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [PES, holographic, retrieval-dimension, capacity, pnp, formalization]
status: current
---

# 检索维度的可观测容量下界：\(2^n\le3^d\)

## 1. 目标

上一轮把全息检索维度定义为沿 `Fin d` 读取 `Option Bool`：

\[
retrieve:Point\to Fin\,d\to Option\,Bool
\]

本轮给维度 \(d\) 一个纯信息论下界：

\[
\boxed{
\text{d 个坐标的完整检索签名最多有 }3^d\text{ 种结果。}
}
\]

新增 Lean：

`ProjectionPhysics/Explorations/PESRetrievalCapacity.lean`

---

## 2. 检索签名

定义状态 \(s\) 的完整检索签名：

\[
retrievalSignature(H,s)
=
fun i:Fin\,d \Rightarrow
retrieve(H.pointAt(s), i)
\]

每个坐标有三种读数：

- `none`：无分支；
- `some true`：支持 true；
- `some false`：支持 false。

所以：

\[
|Fin\,d\to Option\,Bool|=3^d
\]

已证：

```lean
retrievalSignature_capacity
```

---

## 3. 可观测完备性给出容量下界

若检索签名能区分所有状态：

\[
Function.Injective(retrievalSignature(H))
\]

则：

\[
\boxed{
|State|\le3^d
}
\]

对应：

```lean
retrieval_dimension_card_lower_bound
```

对 \(n\)-bit 搜索空间：

\[
State=SearchSpace(n)=Fin\,n\to Bool
\]

有：

\[
\boxed{
2^n\le3^d
}
\]

对应：

```lean
search_retrieval_dimension_lower_bound
```

---

## 4. 具体下界

\(n=10\) 时：

\[
2^{10}=1024
\]

而：

\[
3^6=729<1024
\]

所以若检索签名完备，则：

\[
\boxed{
d\le6\text{ 不可能；必须 }d\ge7.
}
\]

对应：

```lean
no_retrieval_dim_le_6_for_10_bits
```

---

## 5. 这轮推进了什么

之前 \(d\) 只是检索模型里的一个自由坐标数。

现在得到明确必要条件：

\[
\boxed{
\text{检索维度 }d\text{ 至少要大到 }3^d\ge\text{可观测状态数}.
}
\]

与循环相位点容量界并列：

\[
\boxed{
2^n\le q^{kn}
\qquad(\text{点内部相位容量})
}
\]

\[
\boxed{
2^n\le3^d
\qquad(\text{检索读出容量})
}
\]

两条界分别限制：

- 点内部用多少相位槽；
- 外部检索用多少坐标。

---

## 6. 边界

本模块新增的关键假设是：

\[
\boxed{
\text{所有状态都必须由检索签名区分。}
}
\]

如果系统允许不同状态拥有相同检索签名，比如它们只在不可观测相位上不同，则该下界不适用。

没有证明：

- 标准图灵机可多项式时间计算 `retrieve`；
- 检索坐标物理上可测；
- 自然系统满足可观测完备性；
- \(P=NP\)。

只证明：

\[
\boxed{
\text{若检索签名完备，则 }2^n\le3^d\text{ 是硬下界。}
}
\]

---

## 7. 下一步

下一刀可以攻击：

\[
\boxed{
\text{什么物理机制决定有多少状态必须可观测区分？}
}
\]

或者：

\[
\boxed{
\text{检索坐标的读取代价是否与 }3^d\text{ 容量匹配？}
}
\]

如果只有少数“分支结果”需要区分，比如只区分 true/false 两个答案，则 \(3^d\) 下界太强；需要区分的是多少状态/多少分支问题必须额外说明。

---

## 8. 服务器编译

本地不编译；服务器执行：

```bash
lake build ProjectionPhysics.Explorations.PESRetrievalCapacity
```

结果：

- Build completed successfully (6628 jobs)
- 仅 module-system 提示警告，无构建错误。
