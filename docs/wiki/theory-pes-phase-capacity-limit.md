---
title: 闭包符号容量不等于完整相位容量
source: session
created: 2026-12-16
last_confirmed: 2026-12-16
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [PES, holographic, closure-sign, capacity, compact-fiber, formalization]
status: current
---

# 闭包符号容量不等于完整相位容量

## 1. 目标

前面全息容量线用：

\[
q=2,\qquad |SignNestedState(N)|=2^N
\]

推出：

\[
L^d\le2^N
\]

并把 \(N\) 接到紧致频率间隔与能量预算。

本轮攻击关键隐含前提：

\[
\boxed{
\text{每层只存闭包符号 }\pm1\text{，是否等于完整相位状态？}
}
\]

新增 Lean：

`ProjectionPhysics/Explorations/PESPhaseCapacityLimit.lean`

---

## 2. 具体反例：m=1 与 m=3

紧致模 \(m\) 的闭包符号只看奇偶：

- \(m=1\) 为奇数，闭包符号 \(-1\)；
- \(m=3\) 也为奇数，闭包符号 \(-1\)。

已证：

\[
\boxed{
modeClosureSign(1)=modeClosureSign(3)=-1
}
\]

但它们的频率分别为：

\[
\omega_1=\frac{c}{2R},\qquad
\omega_3=\frac{3c}{2R}
\]

对 \(c>0,R>0\)：

\[
\omega_1\ne\omega_3
\]

已证：

\[
\boxed{
compactModeFrequency(R,c,1)\ne compactModeFrequency(R,c,3)
}
\]

所以：

\[
\boxed{
\text{相同闭包符号下至少隐藏了两个不同频率模。}
}
\]

---

## 3. 这是对容量界的真正限制

现在的定理是：

\[
\boxed{
\exists m\ne n,\quad
sign(m)=sign(n)\ \land\ \omega_m\ne\omega_n
}
\]

对应：

```lean
closure_sign_not_injective_on_modes
```

因此：

\[
\boxed{
2^N\text{ 计数的是“闭包符号扇区”容量，不是完整相位/频率容量。}
}
\]

如果每层保留完整相位或频率，那么一个符号位不够：

- 连续相位需要额外信息；
- 紧致模数 \(m\) 也不能由奇偶符号恢复；
- 完整状态容量不能只用 \(2^N\) 表示。

---

## 4. 前面哪些结论仍成立

仍然成立的是：

\[
\boxed{
\text{若每层武断只保留 1 bit 闭包符号，则符号扇区容量为 }2^N。
}
\]

以及紧致模间距：

\[
\Delta\omega=\frac{c}{2R}
\]

和能量预算界。

需要加条件的是：

\[
\boxed{
\text{把完整物理状态等同于闭包符号状态。}
}
\]

本模块把这个隐含条件暴露出来。

---

## 5. 要恢复完整相位容量需要什么

至少需要额外声明：

1. 每层的完整相位状态是否离散；
2. 若离散，每层有多少个可区分相位槽 \(q\)；
3. 是否只把闭包符号当粗粒化标签；
4. 相位状态是否连续，从而容量不再由有限 \(2^N\) 给出。

因此更准确的写法是：

\[
\boxed{
\text{符号层容量 }2^N
\quad\text{vs}\quad
\text{完整相位层容量 }q^N\text{ 或连续容量}
}
\]

---

## 6. 诚实边界

本模块没有证明：

- 自然相位连续；
- 自然相位离散；
- 完整相位必须用多少比特；
- 真实全息编码采用符号还是完整相位；
- 真实宇宙容量界。

它只证明：

\[
\boxed{
\text{闭包符号映射不是完整模状态单射；符号容量不能冒充完整相位容量。}
}
\]

---

## 7. 下一步

下一刀应精确攻击相位离散化：

\[
\boxed{
\text{紧致相位圆的连续值如何粗粒化为 }q\text{ 个可区分槽？}
}
\]

若没有量化步长或截断，完整相位是连续的，则 \(q\) 不是 2，也不是任何固定有限数；这会改变前面的信息容量与能量预算结论。

---

## 8. 编译

本地不编译；服务器执行：

```bash
lake build ProjectionPhysics.Explorations.PESPhaseCapacityLimit
```

结果待填。
