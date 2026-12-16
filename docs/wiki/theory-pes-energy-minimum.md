---
title: 消去未知 N：全息宇宙必须支付的最小总能量预算
source: session
created: 2026-12-16
last_confirmed: 2026-12-16
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [PES, holographic, energy-budget, min-depth, capacity, formalization]
status: current
---

# 消去未知 N：全息宇宙必须支付的最小总能量预算

## 1. 目标

上一轮得到多模总能量预算的必要条件：

\[
\frac{\hbar c}{2R}\cdot\frac{N(N-1)}2\le E_{\rm tot}
\]

其中 \(N\) 仍是未知层数。

本轮把 \(N\) 消掉，得到只依赖宇宙规模与紧致参数的预算下限。

新增 Lean：

`ProjectionPhysics/Explorations/PESHolographicEnergyMinimum.lean`

---

## 2. 消去 N 的关键

符号型全息编码给：

\[
L^d\le2^N
\]

由最小容量深度定义：

\[
N_{\min}(L,d)\le N
\]

二次函数 \(N(N-1)\) 对非负整数 \(N\) 单调，因此：

\[
N_{\min}(N_{\min}-1)\le N(N-1)
\]

代入总和预算界，得到：

\[
\boxed{
\frac{\hbar c}{2R}
\cdot
\frac{
N_{\min}(L,d)\bigl(N_{\min}(L,d)-1\bigr)
}{2}
\le E_{\rm tot}
}
\]

这条式中不再出现未知实际层数 \(N\)。

---

## 3. 定义最小总能量预算

定义：

\[
holographicMinimumEnergyBudget
=
\frac{\hbar c}{2R}
\cdot
\frac{
N_{\min}(N_{\min}-1)
}{2}
\]

已证：

\[
\boxed{
SignHolographicUniverse(L,d,N)
\land EnergyBudget(E_{\rm tot})
\Rightarrow
holographicMinimumEnergyBudget\le E_{\rm tot}
}
\]

对应：

```lean
energyBudget_ge_holographicMinimum
```

---

## 4. 预算低于下限判死

若：

\[
E_{\rm tot}
<
\frac{\hbar c}{2R}
\cdot
\frac{
N_{\min}(L,d)(N_{\min}(L,d)-1)
}{2}
\]

则不存在相应符号型全息模型。

对应：

```lean
no_energyBudget_below_holographicMinimum
```

---

## 5. 具体数字：\(10^3\) 格宇宙

已有：

\[
N_{\min}(10,3)=10
\]

取：

\[
R=1,\qquad c=1,\qquad \hbar=1
\]

则最小预算：

\[
\frac{1\cdot1}{2\cdot1}
\cdot
\frac{10\cdot9}{2}
=
\frac{45}{2}
=
22.5
\]

所以已证：

\[
\boxed{
R=c=\hbar=1\text{ 时，编码 }10^3\text{ 格宇宙的紧致符号全息模型必须满足 }E_{\rm tot}\ge\frac{45}{2}.
}
\]

进一步：

\[
\boxed{
E_{\rm tot}<\frac{45}{2}
\Rightarrow
\text{该模型不存在。}
}
\]

对应：

```lean
holographicMinimumEnergyBudget_10_3
energyBudget_ge_45_2_for_1000_universe
no_energyBudget_below_45_2_for_1000_universe
```

---

## 6. 这轮推进了什么

之前：

- 单模截止只给容量界；
- 多模总预算仍含未知 \(N\)；
- 需要假设层数。

现在得到只依赖：

\[
L,\ d,\ R,\ c,\ \hbar
\]

的最小预算：

\[
\boxed{
E_{\rm tot}^{\min}
=
\frac{\hbar c}{2R}
\cdot
\frac{N_{\min}(N_{\min}-1)}2
}
\]

因此未知 \(N\) 已被容量最小值替代，预算要求变成可计算函数。

---

## 7. 边界

本模块仍依赖：

- 符号型嵌套是每层 1 bit；
- 紧致频率梯从 \(m_0\ge0\) 连续排列；
- N 层共享同一个总能量预算；
- 符号全息编码存在。

没有证明：

- 自然存在有限总能量预算；
- 预算达到上述下限；
- 能量如何在模式间分配；
- 真实系统采用紧致频率梯；
- 真实全息实现。

---

## 8. 下一步

下一步有两个干净选择：

1. **攻击预算来源**：  
   把 \(E_{\rm tot}\) 接到场源能量密度或最大场强：
   \[
   E_{\rm tot}\sim\int\rho_E\,dV
   \]
   若场源给不出 \(\frac{45}{2}\) 量级预算，则模型判死。

2. **放宽共享预算假设**：  
   若 N 层不是同时激发，而只要求时间平均功率预算，则二次界会变弱，需重新推导。

---

## 9. 编译

```bash
lake build ProjectionPhysics.Explorations.PESHolographicEnergyMinimum
```

结果：

- Build completed successfully
- 无 sorry / admit
