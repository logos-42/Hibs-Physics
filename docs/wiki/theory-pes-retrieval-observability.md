---
title: 一次分支扫描不是完整状态编码器：4 输出 vs 3^d 签名
source: session
created: 2026-12-16
last_confirmed: 2026-12-16
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [PES, holographic, retrieval-dimension, scan, observability, formalization]
status: current
---

# 一次分支扫描不是完整状态编码器：4 输出 vs 3^d 签名

## 1. 目标

上一轮得到完整检索签名：

\[
Fin\,d\to Option\,Bool
\]

容量为 \(3^d\)。

本轮区分两件容易混淆的事：

- **完整检索签名**：读取全部 \(d\) 个坐标，容量 \(3^d\)；
- **一次分支扫描** `retrievalScan`：只输出 `Bool × Bool`，最多 4 种结果。

新增 Lean：

`ProjectionPhysics/Explorations/PESRetrievalObservability.lean`

---

## 2. 扫描结果相同则分支行为相同

已证：若两个状态扫描结果相同：

\[
retrievalScan(H,s)=retrievalScan(H,t)
\]

则对每个分支 \(b\in\{true,false\}\)：

\[
\boxed{
branchSuccessful(s,b)
\leftrightarrow
branchSuccessful(t,b)
}
\]

对应：

```lean
retrievalScan_eq_imp_branchSuccessful_iff
```

人话：

\[
\boxed{
\text{一次扫描足以判定 true/false 分支支持；它不区分其他内部差异。}
}
\]

---

## 3. 扫描最多只有 4 种结果

\[
retrievalScan\in Bool\times Bool
\]

容量：

\[
\boxed{
|Bool\times Bool|=4
}
\]

因此若要求扫描在所有状态上单射：

\[
\boxed{
|State|\le4
}
\]

对应：

```lean
scan_injective_states_le_four
scan_output_card
```

---

## 4. 具体判死：3-bit 搜索空间 8 个状态

\[
|SearchSpace(3)|=2^3=8>4
\]

已证：

\[
\boxed{
\text{一次 }retrievalScan\text{ 在 }SearchSpace(3)\text{ 上不可能单射。}
}
\]

对应：

```lean
no_scan_injective_for_searchSpace_three
```

所以：

\[
\boxed{
\text{一次分支扫描只能做判定器，不能当完整状态编码器。}
}
\]

---

## 5. 两套容量必须分清

| 对象 | 容量 | 用途 |
|---|---|---|
| 完整签名 `Fin d → Option Bool` | \(3^d\) | 可区分状态（若可观测完备） |
| 一次 `retrievalScan` | \(4\) | 判定当前 true/false 分支支持 |

因此：

\[
\boxed{
2^n\le3^d
\text{ 只属于完整签名可观测完备，不属于一次 scan。}
}
\]

---

## 6. 这轮推进了什么

上一轮：

\[
2^n\le3^d
\]

是在“完整检索签名可区分所有状态”假设下成立的。

本轮明确指出：

- 如果只关心单次 true/false 分支判断，scan 只有 4 输出；
- 若想用检索维度承载全部 \(2^n\) 状态，必须读取/保留完整 \(d\) 坐标签名；
- 完整签名可区分与一次扫描判定是两个不同接口，不能混用。

---

## 7. 边界

没有证明：

- 标准图灵机多项式时间实现；
- 检索坐标物理可测；
- 自然系统满足完整签名可观测完备性；
- 信息读取次数与实际计算时间的关系；
- \(P=NP\)。

只证明：

\[
\boxed{
\text{一次分支扫描至多 4 输出，不足以单射编码 }n\ge3\text{ 的全部状态。}
}
\]

---

## 8. 下一步

下一刀应继续攻：

\[
\boxed{
\text{完整签名中 }d\text{ 个坐标的读取代价与物理来源。}
}
\]

如果系统只能做一次聚合 scan，则它只能判定分支，不能承载全部状态；若要求读取完整签名，需要 \(d\) 次坐标操作和对应物理/计算成本。

---

## 9. 服务器编译

本地不编译；服务器执行：

```bash
lake build ProjectionPhysics.Explorations.PESRetrievalObservability
```

结果：

- Build completed successfully (6630 jobs)
- 仅 module-system 提示警告，无构建错误。
