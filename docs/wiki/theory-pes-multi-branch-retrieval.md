---
title: 多分支检索维度 sharpness：r 个分支需要 d≥r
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

# 多分支检索维度 sharpness：\(r\) 个分支需要 \(d\ge r\)

## 1. 目标

上一轮证明双分支 sharpness：

同一状态 true/false 都可成功 \(\Rightarrow d\ge2\)，且 \(d=2\) 可达到。

本轮推广到 \(r\) 个不同分支标签：

\[
retrieve:Point\to Fin\,d\to Option(Fin\,r)
\]

每个坐标最多读出一个标签（或 none）。

新增 Lean：

`ProjectionPhysics/Explorations/PESMultiBranchRetrieval.lean`

---

## 2. 同一状态 \(r\) 个分支成功 ⇒ \(d\ge r\)

定义通用接口：

```lean
structure MultiBranchRetrieval (State Point : Type) (r d : ℕ) where
  pointAt : State → Point
  retrieve : Point → Fin d → Option (Fin r)
  branchSuccessful : State → Fin r → Prop
  retrieve_sound : ...
  retrieve_complete : ...
```

若同一状态 \(s\) 的 \(r\) 个分支都可成功：

\[
\boxed{
\forall b:Fin\,r,\ branchSuccessful(s,b)
}
\]

则每个标签 \(b\) 必须有一个坐标 \(i_b\) 读出 `some b`。

不同标签不能共用同一坐标，因为一个坐标只能读出一个 `Option (Fin r)` 值。

所以 \(b\mapsto i_b\) 是单射：

\[
Fin\,r\inj Fin\,d
\]

得到：

\[
\boxed{
r\le d
}
\]

对应：

```lean
all_branch_success_dimension_ge
```

---

## 3. 显式 \(d=r\) 最小模型

定义：

```lean
def multiSharpModel (r : ℕ) :
    MultiBranchRetrieval Unit Unit r r where
  pointAt := fun _ => ()
  retrieve := fun _ i => some i
  branchSuccessful := fun _ _ => True
  ...
```

坐标 \(i\) 直接读出标签 `some i`，并让所有 \(r\) 个分支都可成功。

因此已证 sharpness：

\[
\boxed{
\text{同一状态 }r\text{ 个分支同时成功时，最小检索维度恰为 }r。
}
\]

对应：

```lean
multi_branch_dimension_sharp
```

---

## 4. 完整多分支检索签名容量

定义：

\[
multiSignature(H,s):Fin\,d\to Option(Fin\,r)
\]

每个坐标有：

\[
|Option(Fin\,r)|=r+1
\]

所以完整签名容量：

\[
\boxed{
(r+1)^d
}
\]

对应：

```lean
multiSignature_capacity
```

若完整签名在状态上单射：

\[
Function.Injective(multiSignature(H))
\]

则：

\[
\boxed{
|State|\le(r+1)^d
}
\]

对应：

```lean
multi_signature_injective_card_le
```

---

## 5. 与前几轮的关系

### 容量下界

\[
2^n\le3^d
\]

是 \(r=2\) 时的特例：

\[
(r+1)^d=3^d
\]

### Sharpness 下界

\[
r\le d
\]

是双分支 \(r=2\) 结论的直接推广。

所以现在同时有：

\[
\boxed{
\text{签名容量 }|State|\le(r+1)^d
}
\]

和：

\[
\boxed{
\text{单状态同时分支数 }r\le d
}
\]

两条检索维度约束。

---

## 6. 边界

没有证明：

- 标准图灵机多项式时间实现；
- 自然系统存在多分支同时成功状态；
- 真实检索维度是 \(r\)；
- 物理可实现性；
- \(P=NP\)。

只证明：

\[
\boxed{
\text{给定多分支检索接口，单状态 }r\text{ 分支成功迫使 }d\ge r\text{，且 }d=r\text{ 可达。}
}
\]

---

## 7. 下一步

下一刀可攻：

\[
\boxed{
\text{非平凡分支结构（互斥/依赖/加权）下的最小检索维度}
}
\]

即：

- 若分支互斥，不能同时成功，最小 \(d\) 可能小于 \(r\)；
- 若分支有依赖/冲突，需要更细的编码；
- 物理上到底要求哪些分支同时可成功，仍需来源。

---

## 8. 服务器编译

本地不编译；服务器执行：

```bash
lake build ProjectionPhysics.Explorations.PESMultiBranchRetrieval
```

结果：

- Build completed successfully (6606 jobs)
- 仅 module-system 提示警告，无构建错误。
