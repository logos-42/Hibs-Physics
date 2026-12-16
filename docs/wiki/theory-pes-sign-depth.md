---
title: 符号嵌套层数 N：闭包不足决定与最小容量深度
source: session
created: 2026-12-16
last_confirmed: 2026-12-16
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [PES, holographic, nested-depth, closure, formalization]
status: current
---

# 符号嵌套层数 N：闭包不足决定与最小容量深度

## 1. 目标

上一轮已经推出符号型嵌套层：

\[
q=2
\]

但留下了：

\[
\boxed{
N\text{ 层数从哪里来？}
}
\]

本轮不硬造物理机制，先把两件事说清楚：

1. 闭包律本身是否决定 \(N\)？
2. 容量条件能给出什么干净的 \(N\) 定理？

新增 Lean：

`ProjectionPhysics/Explorations/PESHolographicDepth.lean`

---

## 2. 闭包律不决定 N

对任意有限 \(N\)，都存在非空符号嵌套态：

\[
Nonempty(SignNestedState(N))
\]

已证甚至：

\[
\boxed{
\exists N\ M,\ 0<N\land0<M\land N\ne M
\land Nonempty(SignNestedState(N))
\land Nonempty(SignNestedState(M))
}
\]

例如 \(N=1\) 与 \(N=2\) 都满足闭包符号结构。

人话：

\[
\boxed{
\text{仅有 }\sigma^2=1\text{ 和 }2\pi/4\pi\text{ 变号，选不出一个唯一的层数 }N。
}
\]

所以：

\[
\boxed{
N\text{ 必须来自额外物理输入。}
}
\]

额外输入可能是：

- 频率截断；
- 能量上限；
- 回路深度；
- 全息容量要求。

---

## 3. 容量条件

定义：

\[
SignDepthCaptures(L,d,N)
\leftrightarrow
L^d\le2^N
\]

含义：

- 宇宙有 \(L^d\) 个格点；
- 单点有 \(N\) 层符号态；
- 单点容量为 \(2^N\)。

已证单调性：

\[
SignDepthCaptures(L,d,N)
\Rightarrow
SignDepthCaptures(L,d,N+1)
\]

并证明存在性：

\[
\forall L,d,\ \exists N,\ SignDepthCaptures(L,d,N)
\]

实际上取：

\[
N=L^d
\]

即可，因为：

\[
L^d<2^{L^d}
\]

---

## 4. 最小容量深度 \(N_{\min}\)

定义：

\[
\boxed{
N_{\min}(L,d)
=
\min\{N\in\mathbb N\mid L^d\le2^N\}
}
\]

Lean：

```lean
noncomputable def minSignDepth (L d : ℕ) : ℕ
```

已证：

### 容量成立

\[
\boxed{
L^d\le2^{N_{\min}(L,d)}
}
\]

### 最小性

若：

\[
L^d\le2^N
\]

则：

\[
\boxed{
N_{\min}(L,d)\le N
}
\]

### 低于下限不足

若：

\[
N<N_{\min}(L,d)
\]

则：

\[
\boxed{
\neg SignDepthCaptures(L,d,N)
}
\]

即：

\[
L^d>2^N
\]

---

## 5. 低于下限则全息模型不存在

已证：

若：

\[
N<N_{\min}(L,d)
\]

则：

\[
\boxed{
\neg Nonempty(SignHolographicUniverse(L,d,N))
}
\]

人话：

\[
\boxed{
\text{层数低于容量下限时，任何符号型全息编码都不可能存在。}
}
\]

---

## 6. 单调性

若一个宇宙的格点数不超过另一个宇宙：

\[
L_1^{d_1}\le L_2^{d_2}
\]

则：

\[
\boxed{
N_{\min}(L_1,d_1)\le N_{\min}(L_2,d_2)
}
\]

这说明最小容量深度是宇宙信息量的单调函数。

---

## 7. 但这还不是物理 N

必须明确：

\[
\boxed{
N_{\min}(L,d)\text{ 是容量下界，不是物理层数的来源证明。}
}
\]

它只说明：

- 如果宇宙有 \(L^d\) 个可区分状态；
- 如果单点每层只有一个闭包符号；
- 那么物理层数至少要达到 \(N_{\min}\)。

它没有说明：

- 自然如何产生这些层；
- 为什么层数停在某个值；
- 频率谱是否给出同样的 \(N\)；
- 能量截断如何选择 \(N\)。

所以真实缺口现在精确定位为：

\[
\boxed{
N_{\rm physical}\text{ 的动力学来源}
}
\]

而不是：

\[
\boxed{
N\text{ 的纯容量下界}
}
\]

后者已经形式化。

---

## 8. 边界

本模块没有证明：

- 物理层数等于 \(N_{\min}\)；
- 真实宇宙是有限格点；
- 符号嵌套层是唯一嵌套结构；
- 自然实现全息；
- \(q,N,L,d\) 的物理数值。

---

## 9. 下一步

下一刀可以尝试从“频率层级/紧致模截断”推出 \(N\)：

\[
\boxed{
N_{\rm physical}
\sim
\#\{\text{可闭合的嵌套频率层}\}
}
\]

或者从能量上限得到最大可激发层数：

\[
\omega_N\le\omega_{\rm cutoff}
\]

若无法推出，则 \(N\) 仍是外部输入。

---

## 10. 编译

```bash
lake build ProjectionPhysics.Explorations.PESHolographicDepth
```

结果：

- Build completed successfully
- 无 sorry / admit
