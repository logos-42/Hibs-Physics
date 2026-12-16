---
title: 全息检索维度：一次 Fin d 扫描读出分支支持
source: session
created: 2026-12-16
last_confirmed: 2026-12-16
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [PES, holographic, retrieval-dimension, cyclic-phase, pnp, formalization]
status: current
---

# 全息检索维度：一次 Fin d 扫描读出分支支持

## 1. 来源

参考 P=NP 项目：

- `Pnp/HolographicRetrievalDimension.lean`：沿有限检索维度 `Fin d` 一次扫描；
- 该模块用 `retrieve_sound`、`retrieve_complete` 把扫描结果与分支可成功性精确等价。

本仓库把它抽成不依赖具体约束系统的通用结构：

`ProjectionPhysics/Explorations/PESRetrievalDimension.lean`

---

## 2. 通用全息检索维度模型

定义 `HolographicRetrievalDimension State Point d`：

- `pointAt : State → Point`：状态对应的局部全息点；
- `retrieve : Point → Fin d → Option Bool`：沿第 \(i\) 个检索坐标读出 true/false；
- `branchSuccessful : State → Bool → Prop`：该分支在该状态是否可成功；
- `retrieve_sound`：任何坐标读出 \(b\) 都推出分支可成功；
- `retrieve_complete`：分支可成功则存在某坐标读出 \(b\)。

---

## 3. 一次扫描读出两个分支

定义：

\[
retrievalScan(H,s)
=
(\text{存在坐标读出 true},\ \text{存在坐标读出 false})
\]

已证：

\[
\boxed{
(retrievalScan(H,s))_1=true
\leftrightarrow
\exists i:Fin\,d,\ retrieve(H.pointAt(s),i)=some\,true
}
\]

\[
\boxed{
(retrievalScan(H,s))_2=true
\leftrightarrow
\exists i:Fin\,d,\ retrieve(H.pointAt(s),i)=some\,false
}
\]

对应：

```lean
retrievalScan_fst_eq_true_iff
retrievalScan_snd_eq_true_iff
```

并由 sound/complete 推出：

\[
\boxed{
retrievalSupports(H,s,b)=true
\leftrightarrow
branchSuccessful(s,b)
}
\]

对应：

```lean
retrievalSupports_iff_branchSuccessful
```

也就是说，一次遍历 \(d\) 个检索坐标就精确读到分支支持，不需要遍历全部状态空间。

---

## 4. 扫描确实只遍历 d 个坐标

已证：

\[
|List.finRange(d)|=d
\]

对应：

```lean
retrievalScan_length
```

因此扫描长度由检索维度 \(d\) 控制，而不是由状态数或搜索空间 \(2^n\) 控制。

---

## 5. 实例化到本仓库循环相位模型

定义：

\[
CyclicRetrievalDimension(n,q,k,d)
=
HolographicRetrievalDimension
(SearchSpace\ n)
(HoloPointState\ n\ q\ k)
d
\]

其中：

\[
SearchSpace(n)=Fin\,n\to Bool
\]

\[
HoloPointState(n,q,k)=Fin\,k\to Fin\,n\to ZMod\,q
\]

已证：

```lean
cyclic_retrievalSupports_iff
```

即循环相位全息点上的检索维度一次扫描精确对应分支可成功性。

---

## 6. 这轮推进了什么

之前已有：

- 循环相位容量：
  \[
  |HoloPointState(n,q,k)|=q^{kn}
  \]
- 容量必要：
  \[
  2^n\le q^{kn}
  \]
- 高低频相位可逆耦合。

本轮补齐“检索维度”：

\[
\boxed{
\text{把检索本身写成有限坐标 }Fin\,d\text{，一次扫描即可读出 true/false 分支支持。}
}
\]

并且证明的是精确等价，不是启发式近似。

---

## 7. 诚实边界

没有证明：

- 标准图灵机可以在多项式时间内计算 `retrieve` 并完成该扫描；
- 该检索维度物理可实现；
- 由此推出 \(P=NP\)；
- 自然相位采用循环群 \(ZMod\,q\)；
- 自然世界存在这种全息检索接口。

只证明：

\[
\boxed{
\text{给定检索维度接口，一次 }Fin\,d\text{ 扫描与分支可成功性精确闭合。}
}
\]

---

## 8. 下一步

下一步应继续攻：

\[
\boxed{
\text{检索维度的物理实现和复杂度代价}
}
\]

即：

- 为什么 \(d\) 是多项式大小？
- 读取一个坐标的物理/计算代价是什么？
- 是否需要一次全局扫描原语？
- 这个维度是否来自紧致相位、能量预算还是独立假设？

---

## 9. 服务器编译

本地不编译；服务器执行：

```bash
lake build ProjectionPhysics.Explorations.PESRetrievalDimension
```

结果：

- Build completed successfully (6626 jobs)
- 仅 module-system 提示警告，无构建错误。
