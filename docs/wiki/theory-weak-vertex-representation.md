---
title: 弱顶点表示：缺陷表示下的手征读出
source: session
created: 2026-12-02
last_confirmed: 2026-12-02
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [weak-vertex, representation, chirality, neutrino, formalization]
status: current
---

# 弱顶点表示：缺陷表示下的手征读出

## 目标

把弱顶点 left/right 从裸标签推进为表示读出接口：trivial 表示不能决定初始手征；defect 表示在确定初始映射后可决定 \(\nu/\bar\nu\) 手征。

Lean：`ProjectionPhysics/Explorations/WeakVertexRepresentation.lean`

## 已证

- `RepresentationClass = trivial | defect`；
- `RepresentationClass.ofHolonomy`：plaquette holonomy 读出表示类别；
- `WeakRepresentationRule`：表示类别 + leptonSign → Chirality；
- `trivial_does_not_determine_left/right`：纯规范不能决定初始手征；
- `defect_chirality_of_mapsPositiveToLeft`：缺陷类中选定正取向映到 left 后，手征由取向确定；
- `defect_anti_chirality_opposite`：\(\nu/\bar\nu\) 手征相反；
- `no_natural_left_from_defect_representation`：缺陷结构本身不自然偏好 left。

## 结论

\[
\boxed{
\text{trivial holonomy}
\Rightarrow
\text{left/right 初始约定未定}
}
\]

\[
\boxed{
\text{defect holonomy}+\text{外部初始映射}
\Rightarrow
\nu/\bar\nu\text{ 手征相反且可读出}
}
\]

## 边界

没有推出“为什么选 left 而不是 right”；没有推出完整弱相互作用、耦合或截面。

## 编译

`lake build ProjectionPhysics.Explorations.WeakVertexRepresentation` 成功，无 sorry/admit。
