---
title: 隐源相位 PMNS：纯规范相位不能制造 CP
source: session
created: 2026-12-02
last_confirmed: 2026-12-02
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [PMNS, CP, holonomy, neutrino, formalization]
status: current
---

# 隐源相位 PMNS：纯规范相位不能制造 CP

## 1. 目标

上一阶段已经定位：

- 完整三方向取向可以给第三混合；
- 实取向不能给 CP 相位；
- CP 需要非平凡 holonomy。

本模块把其中“纯规范相位不能制造 CP”写成 Lean 判死。

对应 Lean：`ProjectionPhysics/Explorations/HiddenSourcePMNS.lean`。

---

## 2. 已证定理

| 定理 | 内容 |
|---|---|
| `phasePMNS` | 给 PMNS 每个矩阵元乘相位 |
| `FactorizablePhase` | 可分解相位 \(\theta_{ai}=r_a s_i\) |
| `rephase` | 行/列酉相位重定义 |
| `phase_plaquette` | 酉相位在 Jarlskog plaquette 中相消 |
| `jarlskog_rephase` | Jarlskog 在行列相位下不变 |
| `jarlskog_factorizable` | 可分解相位不改变 Jarlskog |
| `pure_phase_no_cp` | 实 PMNS + 可分解相位 ⇒ \(J=0\) |
| `cp_nonzero_requires_nonfactorizable` | CP 非零 ⇒ 相位不可分解 |

---

## 3. 核心结论

若 PMNS 相位来自纯规范/可分解行列相位：

\[
\theta_{ai}=r_a\,s_i,\qquad |r_a|=|s_i|=1
\]

则 Jarlskog 不变：

\[
J(\theta\circ U)=J(U)
\]

如果底层 PMNS 是实的：

\[
\operatorname{Im}U_{\alpha i}=0
\]

则：

\[
\boxed{
J(\theta\circ U)=0
}
\]

所以：

\[
\boxed{
\text{纯规范相位不能从实重叠中制造 CP。}
}
\]

---

## 4. 解释

这一步把 CP 来源逼到唯一干净位置：

\[
\boxed{
\text{CP 需要不可分解的 plaquette phase。}
}
\]

也就是说：

- 行相位、列相位都可重定义掉；
- 不能写成 \(r_a s_i\) 的相位差才可能有物理 CP；
- 这正是非平凡 holonomy conjugacy class 的结构位置。

---

## 5. 仍未推出

- 非平凡 holonomy 的具体实现；
- \(\delta_{\rm CP}\) 数值；
- PMNS 三个角数值；
- weak chirality；
- 截面。

---

## 6. 编译状态

```bash
lake build ProjectionPhysics.Explorations.HiddenSourcePMNS
```

结果：

- Build completed successfully
- 6373 jobs
- 无 error
- 无 sorry / admit

## 7. 文件与前置

- Lean：`ProjectionPhysics/Explorations/HiddenSourcePMNS.lean`
- 前置页：`theory-full-orientation-mixing.md`
- 关联页：`theory-neutrino-no-go.md`
