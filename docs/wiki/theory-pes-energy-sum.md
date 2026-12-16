---
title: 多模能量总和：二次层数界比单模截止强得多
source: session
created: 2026-12-16
last_confirmed: 2026-12-16
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [PES, holographic, energy-budget, compact-fiber, sum-bound, formalization]
status: current
---

# 多模能量总和：二次层数界比单模截止强得多

## 1. 目标

上一轮只用了“单项能量 ≤ 总预算”：

\[
E_i\le E_{\rm tot}
\]

本轮改用 N 层模式共享总预算时的**总和**：

\[
\sum_i E_i\le E_{\rm tot}
\]

新增 Lean：

`ProjectionPhysics/Explorations/PESHolographicEnergySum.lean`

---

## 2. N 层紧致频率梯的能量总和

第 \(i\) 层能量：

\[
ladderEnergy_i
=
\frac{\hbar c}{2R}(m_0+i)
\]

已证闭式和：

\[
\boxed{
\sum_{i=0}^{N-1} ladderEnergy_i
=
\frac{\hbar c}{2R}
\left(
N m_0+
\frac{N(N-1)}2
\right)
}
\]

---

## 3. 二次层数界

因为 \(m_0\ge0\)，可去掉非负项 \(Nm_0\)，得到必要条件：

\[
\boxed{
\frac{\hbar c}{2R}
\cdot
\frac{N(N-1)}2
\le E_{\rm tot}
}
\]

等价写法：

\[
\boxed{
\frac{\hbar c}{4R}N(N-1)\le E_{\rm tot}
}
\]

这是比单模截断更强的二次限制。

---

## 4. 超界判死

若：

\[
E_{\rm tot}
<
\frac{\hbar c}{2R}
\cdot
\frac{N(N-1)}2
\]

则不存在相应 `EnergyBudget`。

形式化：

```lean
no_energyBudget_of_quadratic_term_gt
```

---

## 5. 具体判死：预算 4 只容得下 4 层

取：

\[
R=c=\hbar=1,\qquad E_{\rm tot}=4
\]

若要放 5 层：

\[
\frac{1\cdot1}{2\cdot1}\cdot\frac{5\cdot4}{2}
=
5>4
\]

所以：

\[
\boxed{
R=c=\hbar=1,\ E_{\rm tot}=4\text{ 时，任何 5 层紧致频率梯都超预算。}
}
\]

对应：

```lean
no_energyBudget4_for_five_layers
```

对比上一轮单模截止：

- 单模截止认为最多 9 层；
- 多模总预算把上限收紧到 4 层。

所以：

\[
\boxed{
\text{“多层同时占预算”比“只看最大单模”强得多。}
}
\]

---

## 6. 这轮推进了什么

之前只有一个较弱的容量界：

\[
L^d\le2^{\lfloor2R E_{\rm tot}/(\hbar c)\rfloor+1}
\]

本轮增加了一个更严格的必要条件：

\[
\boxed{
\frac{\hbar c}{4R}N(N-1)\le E_{\rm tot}
}
\]

因此任何声称多层嵌套全息实现且 N 较大者，不仅需要单个最高模不超预算，还必须支付全部层的总能量。

---

## 7. 边界

本模块假设：

- N 层模式共享同一总能量预算；
- 各模式能量非负；
- 使用连续紧致频率梯。

没有证明：

- 自然存在有限总能量预算；
- 模式之间真的如此分配能量；
- 所有层同时激发；
- 真实全息实现。

如果模式不是同时激发，或能量可在不同时间切片复用，这个二次界会失效。因此它是有条件的强判据，不是无条件物理定理。

---

## 8. 下一步

两个干净方向：

1. **攻击共享预算假设**：  
   如果各层不同时激发，应使用时间平均功率预算而非总能量；二次界会改成别的标度。

2. **攻击预算来源**：  
   从场源总能量或最大场强推出：
   \[
   E_{\rm tot}\sim\int\rho_E\,dV
   \]
   否则总预算仍是外生输入。

---

## 9. 编译

```bash
lake build ProjectionPhysics.Explorations.PESHolographicEnergySum
```

结果：

- Build completed successfully
- 无 sorry / admit
