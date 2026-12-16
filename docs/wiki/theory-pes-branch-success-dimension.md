---
title: 分支成功关系下的最小检索维度精确刻画
source: session
created: 2026-12-16
last_confirmed: 2026-12-16
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [PES, holographic, retrieval-dimension, multi-branch, sharpness, formalization]
status: current
---

# 分支成功关系下的最小检索维度精确刻画

## 1. 目标

前几轮得到：

- 双分支同时成功需要 \(d=2\)；
- 互斥分支只需要 \(d=1\)；
- \(r\) 个分支全部同时成功需要 \(d\ge r\)，且 \(d=r\) 可达。

本轮把它们统一成任意分支成功关系下的**精确最小维度定理**。

新增 Lean：

`ProjectionPhysics/Explorations/PESBranchSuccessDimension.lean`

---

## 2. 成功分支数

对状态 \(s\) 定义：

\[
successCount(s)=
|\{b:Fin\,r\mid success(s,b)\}|
\]

即该状态同时可成功的标签数。

---

## 3. 下界：任何模型都满足 \(successCount(s)\le d\)

在任意多分支检索模型中：

- 每个成功标签 \(b\) 必须选一个坐标 \(i_b\) 读出 `some b`；
- 不同标签不能共用同一坐标；
- 因此 \(b\mapsto i_b\) 是单射。

所以：

\[
\boxed{
successCount(H.branchSuccessful,s)\le d
}
\]

对应：

```lean
successCount_le_dim
```

---

## 4. 上界：按状态成功集合编码可达 \(d=k\)

若对每个状态：

\[
successCount(s)\le k
\]

则构造 \(d=k\) 的模型：

- `Point := Fin k → Option (Fin r)`；
- `pointAt s` 把状态 \(s\) 的成功标签枚举进最多 \(k\) 个坐标；
- `retrieve code i := code i`；
- `branchSuccessful s b := success s b`。

要点：每个状态的成功标签子类型大小不超过 \(k\)，用 `Fintype.equivFin` 枚举到 `Fin k` 的槽位中，空槽为 `none`。

已证：

\[
\boxed{
successCount\text{ 上界为 }k
\Rightarrow
\exists\text{ 维度 }k\text{ 的检索模型}
}
\]

对应：

```lean
exists_model_of_successCount_le
```

---

## 5. 精确刻画定理

合并上下界：

\[
\boxed{
\exists H:MultiBranchRetrieval\ State\ (Fin\,k\to Option(Fin\,r))\ r\ k,
\ \forall s,b,\ H.branchSuccessful(s,b)\leftrightarrow success(s,b)
}
\]

\[
\Longleftrightarrow
\]

\[
\boxed{
\forall s,\ successCount(s)\le k
}
\]

对应：

```lean
minimal_dimension_sharp
```

也就是说：

\[
\boxed{
\text{最小检索维度}
=
\max_{s}|成功分支集合_s|
}
\]

这正是“分支依赖/冲突结构下最小维度的精确刻画”：

- 互斥成功集合大小最大为 1 \(\Rightarrow d=1\)；
- 双分支同时成功最大为 2 \(\Rightarrow d=2\)；
- 允许全部 \(r\) 个同时成功 \(\Rightarrow d=r\)。

---

## 6. 这轮与前几轮的统一

| 结构 | 最大同时成功数 | 最小检索维度 |
|---|---:|---:|
| 互斥分支 | \(1\) | \(1\) |
| 双分支同时成功 | \(2\) | \(2\) |
| 全 \(r\) 分支同时成功 | \(r\) | \(r\) |
| 一般依赖/冲突关系 | \(k\) | \(k\) |

因此之前所有结论现在是一个统一公式的实例。

---

## 7. 边界

没有证明：

- 自然分支成功关系的具体结构；
- 真实最大同时成功分支数；
- 标准图灵机多项式时间；
- 物理可实现性；
- \(P=NP\)。

本定理是**接口层面的精确维度刻画**：给定分支成功关系，最小检索维度等于最大同时成功分支数。

---

## 8. 下一步

下一刀可以攻：

\[
\boxed{
\text{分支成功关系本身从哪里来？}
}
\]

具体：

- 是否来自能量允许的共振分支；
- 是否有冲突图/依赖 DAG；
- 最大同时成功集合是否由物理守恒/带宽限制；
- 该关系是否能由循环相位或紧致谱计算。

如果推不出，则“最大同时成功数”仍是外部描述量。

---

## 9. 服务器编译

本地不编译；服务器执行：

```bash
lake build ProjectionPhysics.Explorations.PESBranchSuccessDimension
```

结果：

- Build completed successfully (6608 jobs)
- 仅弃用（`dif_pos`/`dif_neg`）与 module-system 提示警告，无构建错误。

首次构建缺 `Fintype {b // success s b}` 实例；修复 `6fbb7a5` 后在 `injOf` 单射证明处需展开定义；修复 `f7dd520` 后通过。
