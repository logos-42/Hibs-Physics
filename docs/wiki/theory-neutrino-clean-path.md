---
title: 中微子干净实现路径：隐模态、味基对应、有效弱流
source: session
created: 2026-11-30
last_confirmed: 2026-11-30
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [neutrino, pmns, cp, weak-current, hidden-fiber, formalization]
status: current
---

# 中微子干净实现路径：隐模态、味基对应、有效弱流

## 1. 目标

把 PMNS、CP、质量、截面、弱相互作用从“标准模型外部对象”改成流动态空间中的对应结构。  
本页完成的是**结构对应骨架**，不是标准模型数值推导。

四个 Lean 模块：

1. `ProjectionPhysics/Explorations/HiddenModeSpectrum.lean`
2. `ProjectionPhysics/Explorations/FlavourMassBasis.lean`
3. `ProjectionPhysics/Explorations/NeutrinoCorrespondence.lean`
4. `ProjectionPhysics/Explorations/EffectiveWeakCurrent.lean`

## 2. 第一层：HiddenModeSpectrum

定义：

```lean
HiddenMode := { state : FlowState, sigma : ℂ, closure : ClosureFactor state.hiddenPhase sigma }
MassMode := { hidden : HiddenMode, mu : ℝ }
```

可证：

- 相位平移保持同一 closure factor；
- σ=+1 为玻色型模态，σ=−1 为费米型模态；
- 相位平移不改 σ 与 μ；
- 流动反向不改隐相位闭合模态。

这层把“质量态来自哪里”收束到隐相位闭合模态，而不是裸粒子标签。

## 3. 第二层：FlavourMassBasis

定义 PMNS 型重叠矩阵：

```lean
PMNSMatrix := Fin 3 → Fin 3 → ℂ
U α i := ⟨ν_α^flavor | ν_i^mass⟩
```

可证：

- 行内积与单位性；
- Jarlskog 型 CP-odd 量：
  \[
  J_{\alpha\beta ij}=\operatorname{Im}(U_{\alpha i}U_{\beta j}U_{\alpha j}^*U_{\beta i}^*)
  \]
- CP 共轭使 \(J\mapsto -J\)；
- 实 PMNS 矩阵给 \(J=0\)。

边界：三个混合角与 \(\delta_{\rm CP}\) 的数值不是本层推出的；`PMNSData` 的基本身仍是显式输入。

## 4. 第三层：NeutrinoCorrespondence

定义对应字典：

```lean
Correspondence := {
  pmns : PMNSData
  massMode : MassMode
  mixing : HiddenMixing
  osc : Oscillation
  cp : HiddenCP
  theta_is_coupling : osc.theta = mixing.coupling
}
```

可证：

- 同一隐混合 \(\kappa=0\) 同时关闭质量与两味振荡；
- 隐相位 CP-odd 在 CP 共轭下变号；
- PMNS Jarlskog 在复共轭下变号。

明确缺口：

\[
HiddenCPEqualsPMNSCP := False
\]

即 `HiddenCP.phase` 与 PMNS Jarlskog 的同一性尚未推出；它是映射输入缺口。

## 5. 第四层：EffectiveWeakCurrent

定义有效流：

```lean
flowCurrent s t x = chargeSeed s t x
effectiveLDensity g a b t x = g * J_a(t,x) * J_b(t,x)
```

可证：

- \(g=0\Rightarrow\mathcal L_{\rm eff}=0\)；
- 反转一侧流，\(\mathcal L_{\rm eff}\) 变号；
- 两侧都反转，\(\mathcal L_{\rm eff}\) 不变；
- 中性流不贡献有效耦合；
- νL/antiνR 弱允许，νR/antiνL 弱禁戒。

明确缺口：

\[
FullWeakLagrangianFromEffectiveCurrent := False
\]

即这不是完整标准模型弱拉氏量；没有规范群、W/Z、Higgs 与 Yukawa。

## 6. 编译状态

```bash
lake build \
  ProjectionPhysics.Explorations.HiddenModeSpectrum \
  ProjectionPhysics.Explorations.FlavourMassBasis \
  ProjectionPhysics.Explorations.NeutrinoCorrespondence \
  ProjectionPhysics.Explorations.EffectiveWeakCurrent
```

结果：

- Build completed successfully（4009 jobs）
- 无 error
- 无 sorry / admit
- 仅有 Mathlib module 迁移警告（仓库既有风格）

## 7. 这是否“更干净”

是，但只在结构意义上。

| 旧量 | 新解释 |
|---|---|
| PMNS | 味基/质量基重叠，单位性与 Jarlskog 可证 |
| 精确质量 | μ 响应 + 隐混合；零混合判据可证 |
| 截面 | 有效耦合 × 相空间 × 矩阵元结构式 |
| 弱拉氏量 | 有效流-流耦合 + 手征选择规则 |

不干净的部分仍然是：

- PMNS 三个角与 CP 相位数值；
- 精确质量数值；
- 截面数值；
- 完整 SM 规范拉氏量。

这些必须作为输入，或新增规范/Yukawa/QFT 公设后才能推导。

## 8. 文件

- `HiddenModeSpectrum.lean`
- `FlavourMassBasis.lean`
- `NeutrinoCorrespondence.lean`
- `EffectiveWeakCurrent.lean`
- 前置页：`theory-flow-state-space.md`、`theory-neutrino-no-go.md`
- 后续桥接：`theory-neutrino-bridge.md`
