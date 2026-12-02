---
title: 隐源耦合：从隐流投影构造味源基
source: session
created: 2026-12-02
last_confirmed: 2026-12-02
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [source-coupling, hidden-cycle, PMNS, neutrino, formalization]
status: current
---

# 隐源耦合：从隐流投影构造味源基

## 1. 目标

上一阶段 `FullOrientation` 仍把味源基当输入。

本模块把味源推回已有本体：

\[
\boxed{
source_\alpha
=
\text{隐流分量在三个结构方向上的投影}
}
\]

输入只有：

- `HiddenCycle`：已有隐流分量；
- `PlaneNormalDirection`：已有结构方向；
- 投影后的正交归一条件。

对应 Lean：`ProjectionPhysics/Explorations/HiddenSourceCoupling.lean`。

---

## 2. 已证定理

| 定理 | 内容 |
|---|---|
| `projectCycle` | 隐流分量投影到 \(x/y/n\) 三方向 |
| `projectCycle_reverse` | 隐流反向 ⇒ 投影源反向 |
| `HiddenSourceData` | 隐流源数据与投影正交归一条件 |
| `fullOrientationOf` | 隐源投影生成 `FullOrientation` |
| `hiddenSource_pmns_apply` | PMNS 矩阵元 = 隐源投影 |
| `hiddenSource_pmns_row_unitary` | PMNS 行单位性 |
| `pythagoreanSourceCoupling` | 3-4-5 隐流源见证 |
| `hiddenSource_third_mixing` | 隐源投影给非零第三混合 |

---

## 3. 解释

源耦合不再是裸输入，而是：

\[
source_\alpha(d)
=
\sum_{i}
\mathbf 1_{\mathrm{dir}(i)=d}\,h_\alpha(i)
\]

其中：

- \(h_\alpha(i)\) 是隐流分量；
- \(\mathrm{dir}(i)\) 是该分量所属的结构方向。

隐藏流反向时：

\[
source_\alpha\mapsto -source_\alpha
\]

这与 \(\nu/\bar\nu\) 取向结构相容。

---

## 4. 结果

一旦隐源投影正交归一：

\[
\langle source_\alpha,source_\beta\rangle=\delta_{\alpha\beta}
\]

则自动得到：

\[
U_{\alpha i}
=
\langle source_\alpha,mode_i\rangle
\]

且 PMNS 行单位性由 Parseval 推出。

3-4-5 隐流源给出：

\[
U_{nx}\ne0,\qquad U_{xn}\ne0
\]

说明第三混合可以来自隐源投影，不需要新增本体。

---

## 5. 仍未推出

- 真实隐藏流 \(h_\alpha\) 的具体值；
- PMNS 三个角数值；
- CP holonomy；
- 弱手征；
- 截面。

---

## 6. 编译状态

```bash
lake build ProjectionPhysics.Explorations.HiddenSourceCoupling
```

结果：

- Build completed successfully
- 6429 jobs
- 无 error
- 无 sorry / admit

## 7. 文件与前置

- Lean：`ProjectionPhysics/Explorations/HiddenSourceCoupling.lean`
- 前置页：`theory-hidden-source-pmns.md`
- 关联页：`theory-full-orientation-mixing.md`
