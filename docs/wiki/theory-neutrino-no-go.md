---
title: 中微子五项不可推出性 + 隐相位几何 CP 输入
source: session
created: 2026-11-30
last_confirmed: 2026-11-30
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [neutrino, no-go, CP, hidden-fiber, cross-section, formalization]
status: current
---

# 中微子五项不可推出性 + 隐相位几何 CP 输入

## 1. 本页的公设选择

用户选择：

| 项目 | 选择 |
|---|---|
| 标准模型规范结构 | 不引入 |
| 精确质量机制 | 不新增 |
| CP 相位 | 允许“隐相位几何 CP”作为新物理输入 |
| 实验截面 | 只给结构公式，不推数值 |

因此本页不再试图从仓库公设推出 PMNS 矩阵、完整弱拉氏量或精确质量，而是把这些从现有公设的**不可推出性**写成显式账本。

对应 Lean：`ProjectionPhysics/Explorations/NeutrinoNoGo.lean`。

## 2. 五项不可推出性账本

以下定义不是数学悖论，而是公设选择的诚实登记：

```lean
PMNSFromExistingAxiomsProvided : Prop := False
ExactMassFromExistingAxiomsProvided : Prop := False
NumericalCrossSectionFromExistingAxiomsProvided : Prop := False
FullWeakLagrangianFromExistingAxiomsProvided : Prop := False
CPPhaseFromExistingAxiomsProvided : Prop := False
```

对应定理逐个证明它们的否定。

含义：

- **PMNS 矩阵**：现有结构没有味空间和三个混合角输入；
- **精确质量**：只有 \(m^2=\kappa^2M_0^2\) 的结构式，\(\kappa,M_0\) 无来源；
- **数值截面**：没有 S 矩阵、费曼规则、靶核矩阵元；
- **完整弱拉氏量**：没有 \(SU(2)_L\times U(1)_Y\)、Higgs、Yukawa；
- **CP 相位**：现有 AM4 是 C 对称，不给 CP 破缺。

## 3. 可证的结构性负结果

| 编号 | 定理 | 内容 |
|---|---|---|
| NG1 | `pmns_not_from_existing_axioms` 等五项 | 五项未提供公设的否定 |
| NG2 | `nuL_charge_zero` / `nuR_charge_zero` / `antiNuR_charge_zero` / `antiNuL_charge_zero` | 四种 ν/ν̄ 状态电散度都为 0 |
| NG3 | `charge_cannot_label_flavor` | 任何只依赖电散度的标记都不能区分四种状态 |
| NG4 | `massSq_mixingZero` / `massSq_mixingOne` | 同一 neutrino-like 结构可配不同质量平方 |
| NG5 | `exact_mass_not_determined_by_neutrino_structure` | 精确质量不是现有中微子结构的函数 |
| NG6 | `crossSection_zero_if_GF_zero` / `crossSection_nonneg` | 截面只作为结构公式成立 |
| NG7 | `cpOdd_flips` / `cpEven_preserves` | 隐相位 CP 共轭下 CP-odd 变号、CP-even 不变 |
| NG8 | `cpViolation_observable_iff` | CP-odd 非零 ⟺ CP 共轭给出不同可观测值 |

## 4. 截面结构公式

定义输入：

```lean
CrossSectionInputs := { GF, phaseSpace, matrixElement2, normFactor }
```

结构截面：

\[
\sigma = N\,G_F^2\,\Phi_{\rm phase}\,|\mathcal M|^2
\]

证明：

- \(G_F=0\Rightarrow\sigma=0\)；
- 各因子非负时 \(\sigma\ge0\)；
- 同一 \(e\) 状态可接不同 \(G_F\)、相空间和矩阵元，所以截面不是中微子结构单独决定的。

这只给依赖结构，不给数值。

## 5. 隐相位几何 CP

作为新物理输入：

```lean
HiddenCP := { phase : ℝ }
cpConjugateHidden h := { phase := -h.phase }
cpOdd h := sin h.phase
cpEven h := cos h.phase
```

可证：

\[
\sin(-\phi)=-\sin\phi,\qquad \cos(-\phi)=\cos\phi
\]

所以：

- CP-odd 通道在 CP 共轭下变号；
- CP-even 通道保持；
- CP-odd 非零给出可分辨的 CP 破缺读数。

这是新输入，不是从 AM1–AM4 推出。

## 6. 编译状态

```bash
lake build ProjectionPhysics.Explorations.NeutrinoNoGo
```

结果：

- Build completed successfully（3999 jobs）
- 无 error
- 无 sorry / admit
- 仅有 Mathlib module 迁移警告（仓库既有风格）

## 7. 诚实边界

1. 本页没有完成 SM 中微子物理的推导；它完成的是**不可推出性账本**。
2. `False` 定义表示“本次未允许该输入”，不是从现有公设逻辑推出矛盾。
3. 隐相位 CP 是用户明确允许的新物理输入；它仍不等于 PMNS CP phase 的推导。
4. 截面公式只是结构依赖式，不含数值预测。
5. 若要真正推出 PMNS/CP/质量/截面/弱拉氏量，必须新增规范群、Yukawa 或 QFT 振幅规则；本次选择不允许。

## 8. 文件

- Lean：`ProjectionPhysics/Explorations/NeutrinoNoGo.lean`
- 前置页：`theory-neutrino-hidden-fiber.md`、`theory-neutrino-properties.md`
- 对比页：`theory-antimatter-radioactivity.md`
- 后续底座：`theory-flow-state-space.md`（把态空间写成本体的一部分）
