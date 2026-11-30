---
title: 中微子桥接：PMNS、质量与截面的结构落点
source: session
created: 2026-11-30
last_confirmed: 2026-11-30
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [neutrino, pmns, mass, cross-section, bridge, formalization]
status: current
---

# 中微子桥接：PMNS、质量与截面的结构落点

## 1. 本页做什么

把旧物理量接到 `FlowStateSpace` 与前面四个干净路径模块上。

对应 Lean：`ProjectionPhysics/Explorations/NeutrinoBridge.lean`。

本页完成的不是数值推导，而是结构桥：

\[
\text{旧量} \rightarrow \text{流动态空间中的结构落点}
\]

## 2. PMNS 桥

定义三位复向量与显式内积：

```lean
Vec3 := Fin 3 → ℂ
inner3 u v := Σ_{k=0}^2 u k · star (v k)
```

`FlavourMassBridge` 由五个字段组成：

- `flavor`：味基；
- `mass`：质量基；
- `U`：PMNS 矩阵；
- `overlap_eq`：`U a i = inner3 (flavor a) (mass i)`；
- `unitarity`：`rowUnitary U`。

由此生成：

```lean
toPMNSData B : PMNSData
```

并证明：

\[
U_{\alpha i}=\langle\nu_\alpha^{\rm flavor}|\nu_i^{\rm mass}\rangle
\]

边界：三味正交归一性仍是 `unitarity` 输入，不是从动力学生出的。

## 3. 质量桥

AMC1 的结构形式：

\[
m_{\rm eff}=M_0(1-\mu)
\]

Lean 定义：

```lean
massOfFlowState M0 s := M0 * massFactor s
```

可证：

- \(M_0\ge0\) 且 \(\mu\le1\Rightarrow m\ge0\)；
- 流动反向下质量响应不变。

边界：\(M_0\) 与 \(\mu\) 的数值来源仍未推出。

## 4. 截面桥

把 PMNS 重叠模方作为结构矩阵元：

\[
|\mathcal M_{\alpha i}|^2_{\rm struct}
=
|U_{\alpha i}|^2
=
\operatorname{normSq}(U_{\alpha i})
\]

再放入已有截面模板：

\[
\sigma_{\rm struct}
=
N\,G_F^2\,\Phi\,|\mathcal M_{\alpha i}|^2_{\rm struct}
\]

可证：

- 重叠模方非负；
- \(G_F=0\Rightarrow\sigma=0\)；
- 各因子非负时 \(\sigma\ge0\)。

边界：\(G_F\)、相空间 \(\Phi\)、真实矩阵元的动力学计算仍未推出。

## 5. 编译状态

```bash
lake build ProjectionPhysics.Explorations.NeutrinoBridge
```

结果：

- Build completed successfully（4005 jobs）
- 无 error
- 无 sorry / admit
- 仅有 Mathlib module 迁移警告

## 6. 还差什么

| 项目 | 当前状态 | 需要什么才能继续 |
|---|---|---|
| PMNS 三个角 | 未推出 | 味基/质量基的动力学或实验输入 |
| CP 相位数值 | 未推出 | HiddenCP 到 Jarlskog 的映射输入 |
| 精确质量 | 未推出 | \(\mu,M_0\) 的数值来源 |
| 截面数值 | 未推出 | \(G_F,\Phi,\mathcal M\) 的完整计算 |
| 完整弱拉氏量 | 未推出 | 规范群、Yukawa、QFT 振幅规则 |

## 7. 文件

- Lean：`ProjectionPhysics/Explorations/NeutrinoBridge.lean`
- 前置页：`theory-neutrino-clean-path.md`
