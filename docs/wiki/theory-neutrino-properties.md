---
title: 中微子性质补全：弱手征、轻子号、质量与振荡骨架
source: session
created: 2026-11-30
last_confirmed: 2026-11-30
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [neutrino, weak-interaction, lepton-number, oscillation, hidden-fiber, formalization]
status: current
---

# 中微子性质补全：弱手征、轻子号、质量与振荡骨架

## 1. 本页做什么

把 `theory-neutrino-hidden-fiber.md` 中明确留空的四件事写成可编译的结构骨架：

1. ν/ν̄ 的电中性；
2. 弱手征选择规则；
3. 轻子号区分；
4. 隐左右混合 → 质量 → 两味振荡。

对应 Lean：`ProjectionPhysics/Explorations/NeutrinoPhenomenology.lean`。

**本页不声称**：推出标准模型弱相互作用、PMNS 矩阵、精确质量值、CP 相位或实验截面。

## 2. 状态结构

```lean
structure NeutrinoState where
  e : Excitation
  leptonSign : ℤ
  weakHandedness : WeakHandedness
```

- `e` 是上一层的散度 + 隐相位结构；
- `leptonSign` 是新增轻子号标签：ν = +1，ν̄ = −1；
- `weakHandedness` 是弱手征标签：left / right。

这里明确区分：

- 电散度 \(q=\operatorname{div}C\)：ν 和 ν̄ 都是 0；
- 轻子号 \(\ell\)：ν = +1，ν̄ = −1；
- 弱手征：只接 (left, +1) 与 (right, −1)。

## 3. 定理清单

| 编号 | 定理 | 内容 |
|---|---|---|
| NP1 | `nuL_neutral` / `antiNuR_neutral` | ν/ν̄ 电散度为 0 |
| NP1 | `nuL_antiNuR_same_divergence` | ν 与 ν̄ 电荷通道相同 |
| NP1 | `nuL_antiNuR_opposite_leptonSign` | ν 与 ν̄ 轻子号相反 |
| NP2 | `weakAllowed_nuL` / `weakAllowed_antiNuR` | 左中微子与右反中微子弱允许 |
| NP2 | `not_weakAllowed_nuR` / `not_weakAllowed_antiNuL` | 右中微子与左反中微子弱禁戒 |
| NP3 | `antiState_nuL` / `antiState_antiNuR` | νL 与 antiνR 互为反态 |
| NP3 | `antiState_involutive` | 反粒子变换是对合 |
| NP3 | `weakAllowed_anti_iff` | 弱允许性在反粒子变换下保持 |
| NP4 | `massSq_nonneg` | 质量平方非负 |
| NP4 | `massSq_eq_zero_iff` | 质量为零 ⟺ 无混合或无基准质量 |
| NP4 | `massless_iff_no_mixing` | 基准质量非零时，质量为零 ⟺ 左右隐混合为零 |
| NP5 | `no_osc_zero_mixing` | 混合角为零 ⟹ 两味振荡概率为 0 |
| NP5 | `no_osc_degenerate` | 质量平方退化 ⟹ 两味振荡概率为 0 |
| NP6 | `no_hidden_mixing_no_mass_no_osc` | 同一 hidden mixing 同时关掉质量与振荡 |

## 4. 新解释的可能性

在该骨架里，中微子质量和振荡不是两个独立输入，而是同一 hidden mixing 的两个后果：

\[
m^2=\kappa^2 M_0^2
\]

\[
P_{\alpha\to\beta}
=
\sin^2(2\theta)\,
\sin^2\!\left(\frac{\Delta m^2 L}{4E}\right)
\]

其中 \(\theta\) 与 \(\kappa\) 在本骨架里绑定：

\[
\theta=\kappa
\]

于是：

\[
\kappa=0 \Rightarrow m^2=0 \Rightarrow P_{\alpha\to\beta}=0
\]

这是仓库内可判死的新解释：**若真实中微子的质量通道与振荡通道不能由同一个隐混合参数控制，该解释失败。**

## 5. 编译状态

```bash
lake build ProjectionPhysics.Explorations.NeutrinoPhenomenology
```

结果：

- Build completed successfully（3997 jobs）
- 无 error
- 无 sorry / admit
- 仅有 Mathlib module 迁移警告（仓库既有风格）

## 6. 诚实边界

1. `WeakHandedness` 与 `leptonSign` 是显式输入标签，不是从 \(q=\operatorname{div}C\) 推出的。
2. 弱允许规则只复刻 SM 的左手ν/右手ν̄ 选择，不是推导弱相互作用拉氏量。
3. `HiddenMixing` 的 `coupling` 与 `baseMass` 是质量机制输入；本模块只推导其后果。
4. `oscProb` 是两味概率骨架，不含 PMNS 矩阵、CP 相位与物质效应。
5. 该骨架符合现有中微子的最小性质：中性、轻子号区分、手征选择、质量导致振荡；但不等于标准模型推导。

## 7. 文件

- Lean：`ProjectionPhysics/Explorations/NeutrinoPhenomenology.lean`
- 前置页：`theory-neutrino-hidden-fiber.md`
- 对比页：`theory-antimatter-radioactivity.md`
- 不可推出性账本：`theory-neutrino-no-go.md`
