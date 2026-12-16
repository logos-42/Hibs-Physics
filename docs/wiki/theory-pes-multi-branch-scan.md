---
title: 多分支聚合扫描容量 2^r 与完整签名容量 (r+1)^d
source: session
created: 2026-12-16
last_confirmed: 2026-12-16
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [PES, holographic, retrieval-dimension, multi-branch, scan, capacity, formalization]
status: current
---

# 多分支聚合扫描容量 \(2^r\) 与完整签名容量 \((r+1)^d\)

## 1. 目标

上一轮得到多分支接口：

\[
retrieve:Point\to Fin\,d\to Option(Fin\,r)
\]

并证明最小维度由最大同时成功分支数决定。

本轮区分两种“读出”：

1. **完整坐标签名**：读取所有 \(d\) 个坐标，容量 \((r+1)^d\)；
2. **聚合支持扫描**：只记录每个标签是否被某坐标支持，容量 \(2^r\)。

新增 Lean：

`ProjectionPhysics/Explorations/PESMultiBranchScan.lean`

---

## 2. 聚合支持扫描

定义：

\[
multiRetrievalScan(H,s):Fin\,r\to Bool
\]

第 \(b\) 位为 true 当且仅当：

\[
\exists i:Fin\,d,\ retrieve(H.pointAt(s),i)=some\,b
\]

由 sound/complete 已证：

\[
\boxed{
multiRetrievalScan(H,s)(b)=true
\leftrightarrow
branchSuccessful(s,b)
}
\]

对应：

```lean
multiRetrievalScan_true_iff
```

人话：

\[
\boxed{
\text{聚合扫描精确给出该状态哪些分支可成功，但丢掉坐标位置与标签顺序信息。}
}
\]

---

## 3. 聚合扫描容量只有 \(2^r\)

因为输出空间是：

\[
Fin\,r\to Bool
\]

所以：

\[
\boxed{
|Fin\,r\to Bool|=2^r
}
\]

对应：

```lean
multiRetrievalScan_capacity
```

若聚合扫描在所有状态上单射：

\[
\boxed{
|State|\le2^r
}
\]

对应：

```lean
multiScan_injective_card_le
```

注意此上界与坐标数 \(d\) 无关：

\[
\boxed{
\text{聚合扫描只区分标签支持集合，最多 }2^r\text{ 种结果。}
}
\]

---

## 4. 与完整签名的对照

| 读出方式 | 输出空间 | 容量 |
|---|---|---:|
| 完整坐标签名 | `Fin d → Option (Fin r)` | \((r+1)^d\) |
| 聚合支持扫描 | `Fin r → Bool` | \(2^r\) |

所以：

\[
\boxed{
\text{若要利用 }d\text{ 坐标承载大量状态，必须保留完整坐标向量；}
\text{若只做聚合支持扫描，状态容量最多 }2^r。
}
\]

---

## 5. 双分支特例

取 \(r=2\)：

\[
2^2=4
\]

即之前证明的：

\[
\text{一次双分支聚合扫描最多 4 种结果}
\]

对应：

```lean
double_branch_scan_capacity
```

---

## 6. 这轮推进了什么

前几轮分别得到：

\[
\boxed{
|State|\le(r+1)^d
\qquad(\text{完整多分支签名})
}
\]

\[
\boxed{
d_{\min}=\max_s successCount(s)
\qquad(\text{同时成功分支数 sharpness})
}
\]

现在补上：

\[
\boxed{
|State|\le2^r
\qquad(\text{聚合支持扫描})
}
\]

因此三种容量/维度对象现在完全分开：

1. 坐标数 \(d\) 的最低下界由最大同时成功分支数决定；
2. 完整签名容量是 \((r+1)^d\)；
3. 聚合支持扫描容量只有 \(2^r\)，与 \(d\) 无关。

---

## 7. 边界

没有证明：

- 物理系统采用完整签名还是聚合扫描；
- 标准图灵机多项式时间；
- 自然标签数 \(r\) 或坐标数 \(d\)；
- 物理可实现性；
- \(P=NP\)。

只证明接口层面的容量分离。

---

## 8. 下一步

下一刀可以攻：

\[
\boxed{
\text{聚合扫描在什么条件下可以恢复完整坐标签名？}
}
\]

或：

\[
\boxed{
\text{若只保留聚合支持，是否存在不同状态永久不可区分？}
}
\]

这正是观测完备性的另一面。

---

## 9. 服务器编译

本地不编译；服务器执行：

```bash
lake build ProjectionPhysics.Explorations.PESMultiBranchScan
```

结果：

- Build completed successfully (6608 jobs)
- 仅 module-system 提示警告，无构建错误。
