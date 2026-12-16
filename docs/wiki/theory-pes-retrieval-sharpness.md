---
title: 检索维度 sharpness：双分支同时成功至少需要 d=2
source: session
created: 2026-12-16
last_confirmed: 2026-12-16
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [PES, holographic, retrieval-dimension, sharpness, pnp, formalization]
status: current
---

# 检索维度 sharpness：双分支同时成功至少需要 \(d=2\)

## 1. 来源

参考 P=NP 项目：

- `Pnp/HolographicRetrievalSharpness.lean`：
  - 双分支都可成功时 \(d=1\) 不可能；
  - \(d=2\) 显式模型给出 sharp。
- 本模块在通用 `HolographicRetrievalDimension` 上迁移该结构。

新增 Lean：

`ProjectionPhysics/Explorations/PESRetrievalSharpness.lean`

---

## 2. \(d=1\) 不可能承载双分支

若同一状态 \(s\) 下：

\[
branchSuccessful(s,true)
\]

且：

\[
branchSuccessful(s,false)
\]

则不存在维度 \(d=1\) 的检索模型。

已证：

```lean
no_dim_one_dual
```

原因：

- `Fin 1` 只有一个坐标；
- 该坐标的读数只能是单个 `Option Bool`；
- 不可能同时等于 `some true` 与 `some false`。

人话：

\[
\boxed{
\text{一个坐标一次只能指一个分支，不能同时读出 true 和 false。}
}
\]

---

## 3. 显式 \(d=2\) 最小模型

定义 `dualBranchPoint : Fin 2 → Option Bool`：

- 坐标 0：`some true`；
- 坐标 1：`some false`。

并构造 `dualBranchModel`：

- `State := Unit`；
- `Point := Fin 2 → Option Bool`；
- `branchSuccessful () b := True`（两个分支都可成功）；
- 坐标 0 读出 true，坐标 1 读出 false。

已证 `retrieve_sound` 与 `retrieve_complete` 都满足。

---

## 4. 通用 sharpness 定理

已证：

\[
\boxed{
\text{存在 }d=2\text{ 双分支模型}
}
\]

且：

\[
\boxed{
\forall Point,\ \neg\exists H:HolographicRetrievalDimension\ Unit\ Point\ 1,
\quad branchSuccessful(true)\land branchSuccessful(false)
}
\]

即：

\[
\boxed{
\text{双分支同时可成功时，最小检索维度恰为 }2。
}
\]

对应：

```lean
retrieval_dim_two_sharp_generic
```

---

## 5. 这轮学到了什么

P=NP 的 sharpness 结构说明：

\[
\boxed{
\text{检索维度下界不是只看“状态数”，还要看同一状态需要同时读出多少分支。}
}
\]

- 单分支查询：一个坐标可能够；
- 双分支同时成功：至少 \(2\) 个坐标；
- 更多独立读数会继续抬高最小维度。

---

## 6. 与前面容量下界的关系

现在有两类下界：

### 信息容量下界

若完整检索签名区分全部 \(2^n\) 状态：

\[
2^n\le3^d
\]

### 双分支同时可成功下界

若同一状态 true/false 都可成功：

\[
d\ge2
\]

两者互补：

- 容量下界限制能区分多少状态；
- sharpness 下界限制同一状态下必须读出多少分支。

---

## 7. 边界

本模块没有证明：

- 标准图灵机多项式时间实现；
- 双分支在自然物理系统里同时成立；
- 真实检索维度是 2；
- 物理可测性；
- \(P=NP\)。

只证明：

\[
\boxed{
\text{在通用检索接口中，双分支同时成功的 sharp 最小维度为 }2。
}
\]

---

## 8. 服务器编译

本地不编译；服务器执行：

```bash
lake build ProjectionPhysics.Explorations.PESRetrievalSharpness
```

结果：

- Build completed successfully (6628 jobs)
- 仅 module-system 提示警告，无构建错误。
