---
title: 紧致隐纤维半角振动模：最小中微子本体描述
source: session
created: 2026-12-01
last_confirmed: 2026-12-01
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [neutrino, hidden-fiber, compact-mode, half-angle, fermionic, mass, formalization]
status: current
---

# 紧致隐纤维半角振动模：最小中微子本体描述

## 1. 要验证的简单描述

本页把已有线索合成一个最小描述：

\[
\boxed{
\text{中微子 = 零散度的半角费米型紧致隐纤维振动模}
}
\]

具体前提：

1. 隐纤维是紧致圆；
2. 振动模有整数/半整数绕数；
3. 奇数绕数给 \(\sigma=-1\)，即费米型；
4. 相位载体按 \(c\) 推进：
   \[
   \omega^2=c^2k^2
   \]
5. 质量平方来自内部振动流强：
   \[
   m^2=\omega^2\|amplitude\|^2
   \]

对应 Lean：`ProjectionPhysics/Explorations/CompactHiddenFiberMode.lean`。

## 2. 为什么这是“已有线索的合成”

| 线索 | 来源 |
|---|---|
| 半角相位 \(e^{i\theta/2}\) 是费米型 | `VibrationStatistics` |
| 激发 = 散度 + 隐相位 | `NeutrinoHiddenFiber` |
| 相位按 \(c\) 推进 | SLS1/MF1/N35 主线 |
| \(Q_A\) 以平方因子收缩 | `FlowDynamicsSpectrum` |
| 质量来自振动流强 | `HiddenFiberSpectrum` |
| 紧致圆允许整数/半整数绕数 | `ClosureFactor` 结构 |

本模块没有新增粒子名词，只把这些线索合成一个结构。

## 3. Lean 定义

### 绕数闭包符号

```lean
modeClosureSign m := if Even m then 1 else -1
```

偶数绕数 → 玻色型；奇数绕数 → 费米型。

### 波数

\[
k=\frac{m}{2R}
\]

- \(m=2n\)：整数绕数；
- \(m=2n+1\)：半整数绕数。

已证：

- `wavenumber_half_integer`
- `wavenumber_integer`

### 频平方与质量平方

\[
\omega^2=c^2k^2
\]

\[
m^2=\omega^2\|\text{amplitude}\|^2
\]

已证：

- `omegaSq_nonneg`
- `compactModeMassSq_nonneg`
- `reverseCompactMode_mass`

### 最小半角见证

```lean
halfAngleCompactMode c
```

取：

- `modeIndex = 1`；
- `hiddenPhase = halfAngleHelix`；
- 半径 1；
- 振幅常值 1。

已证：

- 波数 \(1/2\)；
- 闭包为费米型。

## 4. 能解释什么

| 现象 | 解释 |
|---|---|
| 中微子电中性 | 只看隐相位振动，径向散度为零 |
| 费米型统计 | 半整数绕数给 \(\sigma=-1\) |
| 质量非零 | 内部振动没有静止，\(\omega^2>0\) |
| 质量平方结构 | \(m^2=\omega^2\|A\|^2\) |
| 正反同质量 | 反向不改变振幅平方 |
| 轻子号候选 | 半角/环流取向给 ± |

## 5. 不能解释什么

本模块没有推出：

- 三味基数；
- PMNS 三个角；
- CP 相位数值；
- 精确质量数值；
- 截面；
- 弱手征选择；
- 完整弱拉氏量。

代码中显式登记：

```lean
ThreeFlavoursFromCompactMode := False
```

三味仍需下一层谱简并定理。

## 6. 编译状态

```bash
lake build ProjectionPhysics.Explorations.CompactHiddenFiberMode
```

结果：

- Build completed successfully
- 6375 jobs
- 无 error
- 无 sorry / admit
- 仅有 Mathlib module 迁移警告

## 7. 文件与前置

- Lean：`ProjectionPhysics/Explorations/CompactHiddenFiberMode.lean`
- 前置页：`theory-hidden-fiber-spectrum.md`
- 关联页：`theory-neutral-hidden-oscillation.md`
