---
title: 完整三方向取向与 PMNS 第三混合
source: session
created: 2026-12-02
last_confirmed: 2026-12-02
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [PMNS, orientation, neutrino, flavour, formalization]
status: current
---

# 完整三方向取向与 PMNS 第三混合

## 1. 目标

上一轮判死：

\[
\text{纯平面倾斜}
\Rightarrow
\text{PMNS 只有二维旋转，第三方向退耦。}
\]

本模块测试下一步：

\[
\boxed{
\text{完整三方向取向能否给第三混合？}
}
\]

味源不再限制在 \(x/y\) 平面，而是：

\[
s_\alpha=\sum_i R_{\alpha i}e_i
\]

只要求源基正交归一。

对应 Lean：`ProjectionPhysics/Explorations/FullOrientationMixing.lean`。

---

## 2. 已证结果

### 任意完整取向

定义：

```lean
FullOrientation
```

证明：

```lean
full_pmns_row_unitary
```

PMNS 行单位性仍由 Parseval 推出。

---

### 平面倾斜是特例

定义：

```lean
tiltedOrientation
```

证明：

```lean
tiltedOrientation_third_decouples
\]

即平面倾斜特例仍满足：

\[
U_{nx}=U_{ny}=U_{xn}=U_{yn}=0
\]

---

### 勾股取向给第三混合

构造 3-4-5 取向：

\[
s_x=\frac35 e_x+\frac45 e_n
\]

\[
s_y=e_y
\]

\[
s_n=-\frac45 e_x+\frac35 e_n
\]

证明：

```lean
pythagoreanSources_orthonormal
pythagorean_pmns_entries
```

得到：

\[
U_{xx}=3/5,\quad U_{xn}=4/5
\]

\[
U_{nx}=-4/5,\quad U_{nn}=3/5
\]

并证明：

```lean
full_orientation_gives_third_mixing
```

即存在取向使：

\[
U_{nx}\ne0,\qquad U_{xn}\ne0
\]

---

## 3. 解释

这一步说明：

\[
\boxed{
\text{第三混合不需要新本体，只需要味源基不被限制在平面内。}
}
\]

前一阶段失败的原因不是体系不够，而是隐藏假设太窄：

\[
\text{source normal}=\text{mass normal}
\]

一旦允许完整取向，第三方向自然参与 PMNS。

---

## 4. 边界

本模块只证明结构可能性：

- 没有推出真实 PMNS 角；
- 没有推出 CP 相位；
- 没有推出为什么取向取某个值；
- 没有推出弱手征或截面。

CP 仍需非平凡 holonomy。

---

## 5. 编译状态

```bash
lake build ProjectionPhysics.Explorations.FullOrientationMixing
```

结果：

- Build completed successfully
- 6425 jobs
- 无 error
- 无 sorry / admit

## 6. 文件与前置

- Lean：`ProjectionPhysics/Explorations/FullOrientationMixing.lean`
- 前置页：`theory-tilted-pmns-probe.md`
- 关联页：`theory-half-mode-three-embedding.md`
