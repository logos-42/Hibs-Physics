---
title: 倾斜质量比：质量比化为单一倾角公式
source: session
created: 2026-12-02
last_confirmed: 2026-12-02
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [tilt, mass-ratio, neutrino, formalization]
status: current
---

# 倾斜质量比：质量比化为单一倾角公式

## 1. 目标

由倾斜圆投影已知：

\[
R_x=R_0\cos\phi,\qquad R_y=R_0
\]

最低半角参考模给：

\[
\omega^2=\frac{c^2}{4R_0^2}
\]

本模块把这些代入完整质量比并化简，得到只含一个几何变量的公式：

\[
\boxed{
\frac{\Delta_{21}}{\Delta_{31}}
=
\frac{\sin^2\phi}{5+2\sin^2\phi}
}
\]

对应 Lean：`ProjectionPhysics/Explorations/TiltedMassRatio.lean`。

---

## 2. 已证定理

| 定理 | 内容 |
|---|---|
| `tilted_denominator_eq` | 分母 \(=c^2(5+2\sin^2\phi)/8\) |
| `tilted_denominator_ne_zero` | 分母非零 |
| `tilted_mass_ratio` | \(\Delta_{21}/\Delta_{31}=\sin^2\phi/(5+2\sin^2\phi)\) |
| `solve_tilt_from_ratio` | 反解 \(\sin^2\phi=5\rho/(1-2\rho)\) |
| `observed_ratio_gives_sin_sq` | \(\rho=3/100\Rightarrow\sin^2\phi=15/94\) |

---

## 3. 解释

核心结果：

\[
\boxed{
\frac{\Delta_{21}}{\Delta_{31}}
=
\frac{s}{5+2s},
\qquad s=\sin^2\phi
}
\]

反解：

\[
\boxed{
s=\frac{5\rho}{1-2\rho}
}
\]

观察量级 \(\rho\approx0.03\) 对应：

\[
\sin^2\phi\approx\frac{15}{94}
\]

这不是从第一原理推出 \(\phi\)，而是把实验结果翻译成几何倾角约束。

---

## 4. 这步的干净点

质量比不再依赖三个自由振幅，而依赖一个几何量：

\[
\phi=\text{同一紧致隐纤维平面的倾角}
\]

所以：

- 质量层级有单一几何自由度；
- 可判死：若实验比值不落在 \((0,1/2)\)，该倾斜圆模型失败；
- 不调参数，只做结构反解。

---

## 5. 仍未推出

- 为什么 \(\phi\) 取某个具体值；
- PMNS、CP、弱手征、截面；
- 绝对质量尺度。

---

## 6. 编译状态

```bash
lake build ProjectionPhysics.Explorations.TiltedMassRatio
```

结果：

- Build completed successfully
- 7179 jobs
- 无 error
- 无 sorry / admit

## 7. 文件与前置

- Lean：`ProjectionPhysics/Explorations/TiltedMassRatio.lean`
- 前置页：`theory-tilted-circle-projection.md`
- 关联页：`theory-normal-compensation-average.md`
