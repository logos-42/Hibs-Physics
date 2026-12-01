---
title: 中微子读出重组：环流、质量、取向、PMNS、holonomy
source: session
created: 2026-12-01
last_confirmed: 2026-12-01
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [neutrino, recombination, circulation, pmns, holonomy, formalization]
status: current
---

# 中微子读出重组：环流、质量、取向、PMNS、holonomy

## 1. 目标

把“中微子 = 无散度隐环流；味/CP/质量/弱选择 = 环流的谱、取向和 holonomy 读出”写成结构桥。

对应 Lean：`ProjectionPhysics/Explorations/NeutrinoRecombination.lean`。

这不是完整标准模型推导，而是把已有模块的可证结果打包成统一读出接口。

## 2. RecombinationPackage

```lean
RecombinationPackage n := {
  circulation : HiddenNeutrino n
  pmns : PMNSData
}
```

它把两个已证层放在一起：

- `HiddenNeutrino`：电中性隐纤维环流；
- `PMNSData`：味基/质量基重叠矩阵。

## 3. 可证读出

| 编号 | 定理 | 内容 |
|---|---|---|
| NR1 | `recombination_neutral` | 隐环流无散度，电中性 |
| NR2 | `recombination_mass_nonneg` | 环流质量平方非负 |
| NR3 | `recombination_anti_same_mass` | ν/ν̄ 同质量 |
| NR4 | `recombination_anti_lepton_sign` | ν/ν̄ 轻子号取向相反 |
| NR5 | `recombination_pmns_cp_flip` | PMNS Jarlskog 在 CP 共轭下变号 |
| NR6 | `hasConjugationSignal_iff` | holonomy 若要作为读出，必须不是共轭不变量 |
| NR7 | `recombination_closed_pure_holonomy` | 纯规范闭合路径 holonomy = 1 |
| NR8 | `weak_chirality_readout_not_derived` | 弱手征仍未由取向推出 |

## 4. 解释范围

能解释：

1. **电中性**：环流无散度；
2. **质量**：质量平方来自环流流强；
3. **ν/ν̄ 区分**：环流取向相反；
4. **同质量**：平方量在反向下不变；
5. **PMNS CP 结构**：Jarlskog CP-odd；
6. **holonomy 读出条件**：非共轭不变量才可能携带手性/CP 信息；
7. **纯规范边界**：单值隐相位闭合路径不产生非平凡 holonomy。

不能解释：

- 三味谱；
- PMNS 三个角；
- CP 相位数值；
- 精确质量；
- 截面；
- 弱手征选择规则；
- 完整弱拉氏量。

## 5. 编译状态

```bash
lake build \
  ProjectionPhysics.Explorations.NeutralHiddenOscillation \
  ProjectionPhysics.Explorations.NeutrinoRecombination
```

结果：

- Build completed successfully
- 6377 jobs
- 无 error
- 无 sorry / admit
- 仅有 Mathlib module 迁移警告

## 6. 文件与前置

- Lean：`ProjectionPhysics/Explorations/NeutrinoRecombination.lean`
- 前置页：`theory-neutral-hidden-oscillation.md`、`theory-neutrino-clean-path.md`
- 关联页：`theory-flow-gauge-dynamics.md`
