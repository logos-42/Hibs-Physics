---
title: 谱选择规则：味源精确匹配谱模
source: session
created: 2026-12-02
last_confirmed: 2026-12-02
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [spectrum, selection-rule, PMNS, neutrino, formalization]
status: current
---

# 谱选择规则：味源精确匹配谱模

## 目标

把 `HiddenSourceSpectrum` 中抽象的 \(r:\alpha\to\kappa\) 推进为由谱匹配条件选出的规则。

Lean：`ProjectionPhysics/Explorations/SpectralSelectionRule.lean`

## 已证

- `ExactSpectralSources`：每个味源精确等于某个谱模；
- `selectionRule`：由 Classical.choose 选出匹配谱标签；
- `selectionRule_spec`：源等于被选中的谱模；
- `mode_index_unique_of_source`：同一源不能匹配两个不同正交谱模；
- `selectionRule_injective`：选择规则单射；
- `exactFlavourSpectrum_pmns_delta`：PMNS 行为 delta；
- `exactFlavourSpectrum_pmns_row_unitary`：行单位性仍成立。

## 结论

\[
\boxed{
source_\alpha = mode_{r(\alpha)}
\Rightarrow
U_{\alpha k}=\delta_{k,r(\alpha)}
}
\]

这不是输入 PMNS，而是在“源精确等于谱模”时推出 PMNS 的离散重叠结构。

## 边界

不推出具体三代编号、PMNS 角、CP、质量数值或弱手征。

## 编译

`lake build ProjectionPhysics.Explorations.SpectralSelectionRule` 成功，无 sorry/admit。
