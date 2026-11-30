---
title: 流动态空间：把态空间写成本体的一部分
source: session
created: 2026-11-30
last_confirmed: 2026-11-30
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [state-space, flow-space, divergence, hidden-fiber, mu, formalization]
status: current
---

# 流动态空间：把态空间写成本体的一部分

## 1. 为什么这一步是干净的

不先加粒子名词，而是先把仓库已有对象组织成态空间：

\[
\mathcal S=\{(C,\theta,\mu)\}
\]

其中：

- \(C\)：空间流场；
- \(\theta\)：隐纤维相位；
- \(\mu\)：抹平进度 / 质量取消状态。

电荷散度不是新本体，而是导出量：

\[
q=\operatorname{div}C
\]

在 1+1 差分骨架中用：

```lean
chargeSeed s t x = Dx s.C t x
```

表示。

对应 Lean：`ProjectionPhysics/Explorations/FlowStateSpace.lean`。

这一步干净，因为没有引入 Hilbert space、规范群、PMNS 或质量数值；所有结构都来自已有变量。

## 2. 定理清单

| 编号 | 定理 | 内容 |
|---|---|---|
| FS1 | `chargeSeed` / `NeutralAt` / `ChargedAt` | 电荷散度、局部中性、局部带电都是导出判据 |
| FS2 | `reverseFlow_involutive` | 流动反向是对合 |
| FS2 | `chargeSeed_reverse` | \(C\mapsto-C\Rightarrow q\mapsto-q\) |
| FS2 | `neutralAt_reverse` | 中性在反向下保持 |
| FS3 | `shiftPhase_closure` | 相位平移保持闭合相因子 |
| FS3 | `shiftPhase_preserves_bosonic/fermionic` | 相位平移不改变玻色/费米型 |
| FS4 | `updateMu_zero` / `updateMu_one` | \(\eta=0\) 不动；\(\eta=1\) 到 \(\mu=1\) |
| FS4 | `massFactor_reverse` | 质量响应因子 \(1-\mu\) 在反向下不变 |
| FS5 | `neutrinoLikeState_reverse_iff` | neutrino-like 态类是 C-even |
| FS5 | `photonLikeState_reverse_iff` | photon-like 态类是 C-even |
| FS6 | `neutrinoLike_not_charged` | neutrino-like 态不带电 |
| FS6 | `updateMu_preserves_charge_and_phase` | μ 更新不改电荷和隐相位 |

## 3. 态类不是粒子名词

本页定义的是态类，不是物理粒子：

```lean
GloballyNeutral s := ∀ t x, NeutralAt s t x
PhotonLikeState s := GloballyNeutral s ∧ IsBosonicF s.hiddenPhase
NeutrinoLikeState s := GloballyNeutral s ∧ IsFermionicF s.hiddenPhase
```

含义：

- photon-like：零散度 + 玻色型隐相位；
- neutrino-like：零散度 + 费米型隐相位。

这只是结构筛选：

\[
q=0,\quad \sigma=-1
\]

不是声称已经推出真实中微子的质量、PMNS 或截面。

## 4. 这一步实现的目标

实现的是：

\[
\boxed{
\text{把粒子名词变成态空间中的可判等价类}
}
\]

具体目标：

1. 给后续所有粒子解释一个共同本体底座；
2. 把电荷、统计性、质量响应从态变量中导出；
3. 证明流动反向、相位平移、μ 更新在态上的作用；
4. 证明 neutrino-like / photon-like 态类在这些变换下稳定；
5. 明确 PMNS、精确质量、散射截面仍不可由该底座推出。

## 5. 编译状态

```bash
lake build ProjectionPhysics.Explorations.FlowStateSpace
```

结果：

- Build completed successfully（3995 jobs）
- 无 error
- 无 sorry / admit
- 仅有 Mathlib module 迁移警告（仓库既有风格）

## 6. 诚实边界

1. `FlowState` 不是 Hilbert space；它是本体配置态。
2. `chargeSeed` 是 1+1 差分骨架中的散度种子，不是完整 3D div。
3. `PhotonLikeState` / `NeutrinoLikeState` 是结构态类，不是粒子本体断言。
4. μ 更新是 MUFC 的态更新，不解释 η 的来源。
5. 本模块没有推出 PMNS、质量数值、CP 相位或截面；它只是干净的态空间底座。

## 7. 文件与后续

- Lean：`ProjectionPhysics/Explorations/FlowStateSpace.lean`
- 前置页：`theory-neutrino-no-go.md`
- 后续方向：`theory-neutrino-clean-path.md`（隐模态、PMNS/味基对应、有效弱流）。
