---
title: 紧致圆不给最大能量：E_max 是独立物理输入
source: session
created: 2026-12-16
last_confirmed: 2026-12-16
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [PES, holographic, compact-fiber, energy-cutoff, no-go, formalization]
status: current
---

# 紧致圆不给最大能量：E_max 是独立物理输入

## 1. 目标

上一轮把全息容量界推进到：

\[
L^d\le2^{\left\lfloor2R E_{\max}/(\hbar c)\right\rfloor+1}
\]

但剩余缺口是：

\[
E_{\max}\text{ 从哪里来？}
\]

本轮先做干净 no-go：紧致相位圆是否会自动给有限能谱上界？

新增 Lean：

`ProjectionPhysics/Explorations/PESHolographicEnergyUnbounded.lean`

---

## 2. 紧致模频率无上界

已有紧致模频率：

\[
\omega_m=\frac{c\,m}{2R},\qquad m\in\mathbb N
\]

已证：

\[
\boxed{
\forall B\in\mathbb R,\ \exists m\in\mathbb N,\quad
B<\frac{cm}{2R}
}
\]

即紧致圆的模数没有天然上界，频率可以任意高。

---

## 3. 能量也无上界

取：

\[
E_m=\hbar\omega_m
\]

若：

\[
\hbar>0,\quad c>0,\quad R>0
\]

则对任意能量上限 \(E\)，存在模数 \(m\) 使：

\[
\boxed{
E<\hbar\omega_m
}
\]

所以紧致模能量本身无上界。

---

## 4. 不存在统一的紧致能量上界

已证：

\[
\boxed{
\neg\exists E_{\rm bound},\
\forall m\in\mathbb N,\
\hbar\omega_m\le E_{\rm bound}
}
\]

人话：

\[
\boxed{
\text{仅凭紧致相位量子化，不能推出有限最大能量 }E_{\max}。
}
\]

---

## 5. 这把上一轮缺口说清了

紧致相位圆给的是：

\[
\boxed{
\text{离散频率间隔 }\frac{c}{2R}
}
\]

它不给：

\[
\boxed{
\text{最大频率 / 最大能量 }E_{\max}
}
\]

所以：

\[
\boxed{
E_{\max}\text{ 必须来自额外物理输入。}
}
\]

可能来源：

- 总场能量预算；
- 最大场强或能量密度上限；
- 局域相位锁定能；
- 动力学耗散/辐射截止；
- 或直接作为外部参数。

---

## 6. 这不是坏消息

它排除了一个含糊说法：

\[
\text{“因为是紧致的，所以谱自然有限。”}
\]

正确说法是：

\[
\boxed{
\text{紧致性给离散谱；有限最大能量还需要能量预算或动力学截断。}
}
\]

因此下一步的数学问题变干净：

\[
\boxed{
E_{\max}\sim E_{\rm budget}(\text{场强、几何、材料})
}
\]

如果给不出，就必须把 \(E_{\max}\) 登记为独立输入，不能冒充量子化结果。

---

## 7. 边界

没有证明：

- 自然使用紧致频率梯；
- 自然界存在有限 \(E_{\max}\)；
- 场能量预算如何给出 \(E_{\max}\)；
- 真实宇宙满足全息容量界；
- 真实全息实现。

只证明：

\[
\boxed{
\text{紧致量子化本身不限制最大模数/最大能量。}
}
\]

---

## 8. 下一步

下一刀应尝试从场源能量账本推出 \(E_{\max}\)：

- 若总能量有限，则任一模式能量不能超过总能量；
- 若场强有上限，则能量密度积分给上界；
- 若存在耗散截止，则高模被压制。

否则 \(E_{\max}\) 是独立外部参数。

---

## 9. 编译

```bash
lake build ProjectionPhysics.Explorations.PESHolographicEnergyUnbounded
```

结果：

- Build completed successfully
- 无 sorry / admit
