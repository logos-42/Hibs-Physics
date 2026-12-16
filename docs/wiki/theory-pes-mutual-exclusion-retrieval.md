---
title: 互斥分支把检索维度降到 1
source: session
created: 2026-12-16
last_confirmed: 2026-12-16
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [PES, holographic, retrieval-dimension, mutual-exclusion, sharpness, formalization]
status: current
---

# 互斥分支把检索维度降到 1

## 1. 目标

上一轮得到：

\[
\text{同一状态 }r\text{ 个分支同时成功}
\Rightarrow d\ge r
\]

本轮攻击一个容易误读的推广：

\[
\boxed{
\text{“标签总数是 }r\text{ ”是否就意味着检索维度一定 }d\ge r？
}
\]

答案是否定的。关键不是标签总数 \(r\)，而是：

\[
\boxed{
\text{同一状态必须同时读出多少个分支。}
}
\]

新增 Lean：

`ProjectionPhysics/Explorations/PESMutualExclusionRetrieval.lean`

---

## 2. 两个不同分支同时成功 ⇒ \(d\ge2\)

若某状态 \(s\) 有两个不同标签 \(b\ne c\) 都可成功，则它们各自需要坐标读出：

- 一个坐标读出 `some b`；
- 一个坐标读出 `some c`。

同一坐标不能同时等于两个不同值，所以这两坐标必须不同，故：

\[
\boxed{
2\le d
}
\]

对应：

```lean
two_distinct_branches_dim_ge_two
```

---

## 3. 任意 \(d=1\) 模型自动互斥

若：

\[
H:MultiBranchRetrieval\ State\ Point\ r\ 1
\]

则同一状态不能有两个不同成功分支：

\[
\boxed{
H.branchSuccessful(s,b)\land
H.branchSuccessful(s,c)
\Rightarrow b=c
}
\]

对应：

```lean
dim_one_at_most_one
```

人话：

\[
\boxed{
\text{一个坐标一次只能说出一个标签，所以 }d=1\text{ 天然只能承载互斥分支。}
}
\]

---

## 4. 互斥情形 \(d=1\) 足够

给定任意状态类型 `State` 和唯一成功标签函数：

\[
success:State\to Option(Fin\,r)
\]

构造：

- `Point := Option (Fin r)`；
- `pointAt := success`；
- `retrieve p _ := p`（单坐标直接读出唯一标签）；
- `branchSuccessful s b := success s = some b`。

已证 sound / complete 成立，并证明：

\[
\boxed{
\forall s\ b\ c,\ branchSuccessful(s,b)\land branchSuccessful(s,c)\Rightarrow b=c
}
\]

以及存在性：

```lean
mutually_exclusive_one_dimension
```

即：

\[
\boxed{
\text{每个状态至多一个分支成功时，不管标签总数 }r\text{ 多大，}d=1\text{ 都足够。}
}
\]

---

## 5. 修正后的检索维度规律

现在不是：

\[
\boxed{
d\ge\text{标签总数 }r
}
\]

而是：

\[
\boxed{
d\ge
\text{同一状态必须同时读出的分支数}
}
\]

具体：

| 同时成功分支数 | 最小检索维度 |
|---:|---:|
| 至多 1 个（互斥） | \(1\) |
| 2 个不同分支 | \(\ge2\)，且 \(2\) 可达 |
| \(r\) 个全部同时成功 | \(r\)，且 \(r\) 可达 |

---

## 6. 这轮推进了什么

上一轮的多分支 sharpness 仍然对：

\[
\text{所有 }r\text{ 个分支同时成功}
\]

成立。

但本轮明确了它的适用边界：

\[
\boxed{
\text{单状态同时成功的分支数决定下界，总标签数不决定下界。}
}
\]

所以真实系统若只有互斥分支，则检索维度下界立即从 \(r\) 降到 \(1\)。

---

## 7. 边界

没有证明：

- 自然系统分支是互斥还是可同时成功；
- 真实标签总数或同时成功分支数；
- 标准图灵机多项式时间；
- 物理可实现；
- \(P=NP\)。

只证明：

\[
\boxed{
\text{在通用检索接口中，互斥分支可压缩到单坐标；只有同时成功分支数才推高维度。}
}
\]

---

## 8. 下一步

下一刀可以攻：

\[
\boxed{
\text{分支之间的依赖/冲突关系决定最小维度}
}
\]

若分支可成组同时成功、存在冲突图或依赖 DAG，则最小检索维度可能等于：

\[
\text{最大同时可成功分支集合大小}
\]

即某个冲突图的团数/宽度，而不是分支总数。

---

## 9. 服务器编译

本地不编译；服务器执行：

```bash
lake build ProjectionPhysics.Explorations.PESMutualExclusionRetrieval
```

结果：

- Build completed successfully (6608 jobs)
- 仅 module-system 提示警告，无构建错误。

首次服务器构建在坐标不等式证明处失败，修复提交 `79b5ce7` 后通过。
