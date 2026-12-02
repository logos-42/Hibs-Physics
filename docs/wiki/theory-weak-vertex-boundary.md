---
title: 弱顶点边界：取向反向不足以决定初始手征
source: session
created: 2026-12-02
last_confirmed: 2026-12-02
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [weak-vertex, chirality, neutrino, boundary, formalization]
status: current
---

# 弱顶点边界：取向反向不足以决定初始手征

## 目标

把弱手征从裸标签推进为明确边界：隐环流取向能推出反态相反，但不能单独决定初始 left/right。

Lean：`ProjectionPhysics/Explorations/WeakVertexBoundary.lean`

## 已证

- `leptonSign`：从环流总量读取取向；
- `anti_leptonSign`：反中微子取相反取向；
- `leftPositiveRule` / `rightPositiveRule`：两种初始映射；
- `leftPositiveRule_anti_opposite` / `rightPositiveRule_anti_opposite`：两种映射都给反态相反；
- `orientation_flip_does_not_determine_initial_chirality`：取向反向不能决定初始约定。

## 结论

\[
\boxed{
\text{取向反向不足以推出 left/right；还需要弱顶点表示映射。}
}
\]

这是一条干净 no-go：

- 可以证明 \(\nu\) 与 \(\bar\nu\) 选择相反；
- 不能仅靠取向证明 \(\nu_L,\bar\nu_R\) 而不是反向约定。

## 边界

未推出完整弱相互作用、耦合、截面或 PMNS 数据；left/right 仍是额外表示映射假设。

## 编译

`lake build ProjectionPhysics.Explorations.WeakVertexBoundary` 成功，无 sorry/admit。
