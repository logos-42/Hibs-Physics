---
title: 黑洞结构的干净推导：从空间流势到 Schwarzschild 半径
source: session
created: 2026-12-18
last_confirmed: 2026-12-18
audience: self
stage: draft
schema_version: 2
confidence: medium
entity_type: claim
tags: [blackhole, space-flow, horizon, schwarzschild, redshift, phase]
status: current
---

# 黑洞结构的干净推导

对应 Lean：`ProjectionPhysics/Explorations/BlackHoleDerivation.lean`

这一页把“黑洞”在物理学口径下压成一条代数链：

\[
\Phi_{\rm flow}=\frac{v^2}{2}
\quad\rightarrow\quad
v_{\rm esc}^2=\frac{2GM}{r}
\quad\rightarrow\quad
v=c
\quad\rightarrow\quad
r_s=\frac{2GM}{c^2}.
\]

解释层是：黑洞不是“空间里有个无限重的球”，而是空间流场出现足够强的内向汇；视界是空间流速度达到光速的面。

---

## 1. 逃逸速度与牛顿势

定义：

\[
v_{\rm esc}^2(G,M,r)=\frac{2GM}{r},
\qquad
\Phi_N(G,M,r)=\frac{GM}{r},
\qquad
\Phi_{\rm flow}(v)=\frac{v^2}{2}.
\]

已证：

\[
\boxed{
v_{\rm esc}^2=2\Phi_N
}
\]

以及若 \(v^2=v_{\rm esc}^2\)，则

\[
\boxed{
\Phi_{\rm flow}(v)=\Phi_N.
}
\]

也就是说，在空间流口径下，牛顿势就是空间流动能势的一半匹配；逃逸速度平方是空间流势的两倍。

---

## 2. 视界半径：\(r_s=2GM/c^2\)

定义：

\[
r_s(G,M,c)=\frac{2GM}{c^2}.
\]

已证（\(G>0,M>0,c>0\)）：

\[
\boxed{
v_{\rm esc}^2(r_s)=c^2
}
\]

以及对 \(r>0\)：

\[
\boxed{
v_{\rm esc}^2(r)=c^2
\iff
r=r_s.
}
\]

因此视界不是额外塞入的数字，而是“空间流速度达到光速”与“牛顿势匹配”两条关系交叉后的唯一解：

\[
\boxed{
v=c
\iff
r=\frac{2GM}{c^2}.
}
\]

内外区判据：

\[
\boxed{
r<r_s
\iff
c^2<v_{\rm esc}^2(r).
}
\]

所以黑洞内部就是逃逸速度平方超过光速平方的区域。

---

## 3. 红移因子在视界归零

定义红移因子平方：

\[
Z(G,M,c,r)=1-\frac{r_s}{r}.
\]

已证它与弱场势形式一致：

\[
\boxed{
Z=1-\frac{2\Phi_N}{c^2}
=1-\frac{v_{\rm esc}^2}{c^2}.
}
\]

因此：

\[
\boxed{
Z(r_s)=0
}
\]

外部 \(r>r_s\) 时 \(Z>0\)，内部 \(r<r_s\) 时 \(Z<0\)。解释层：

- 外部：红移因子有限，光锥仍开放；
- 视界：红移因子归零，外部时间读数冻结；
- 内部：\(g_{tt}\) 角色互换，向外方向不再是逃逸方向。

这组结论与标准 Schwarzschild 口径的视界/红移数值一致，但推导语言换成了“空间流势 + 光速面”。

---

## 4. 向外相位前缘速度冻结

定义向外相位前缘速度（取内向空间流速度为 \(v\)）：

\[
w_{\rm out}=c-v.
\]

已证：

\[
\boxed{
w_{\rm out}=0\iff v=c
}
\]

\[
\boxed{
w_{\rm out}<0\iff c<v
}
\]

\[
\boxed{
0<w_{\rm out}\iff v<c.
}
\]

因此：

- 视界 \(v=c\)：向外相位前缘冻结；
- 内部 \(v>c\)：向外相位前缘也被拖向内；
- 外部 \(v<c\)：向外相位前缘仍可向外。

同时，Gordon 河流模型中的向外位移 \(\mathrm{d}x=(v-c)\mathrm{d}t\) 满足：

\[
\boxed{
(v-c)\mathrm{d}t=-w_{\rm out}\mathrm{d}t.
}
\]

所以旧的 BH3“逃逸不可能”结论与这里的相位前缘冻结是同一条件的两种读法。

---

## 5. 与 SLS2 口径的统一

这里要分清两个对象：

1. **自由光子（SLS2）**：光子完全随空间流动，坐标速度就是空间流速度；黑洞内向流中它没有逆流模式，逃逸不可能。
2. **向外相位前缘**：\(w_{\rm out}=c-v\) 是波前/相位读出，不是自由光子相对空间运动的独立速度。

所以本模块同时给出两套一致的判据：

\[
\boxed{
\text{随流光子无法逃逸}
}
\qquad\text{与}\qquad
\boxed{
w_{\rm out}\le0\ (v\ge c).
}
\]

它们都来自同一视界条件 \(v=c\)，没有相互冲突。

---

## 6. 本轮推进了什么

以前已有：

- `BlackHoleWormhole.lean`：视界 = 光速面、红移冻结、逃逸不可能；
- `SpaceGravity.lean`：弱场势 \(\Phi=v^2/2\)；
- `SpaceMetric.lean`：固有时与度规二次型。

本轮新增：

\[
\boxed{
\Phi_{\rm flow}=\Phi_N
\Rightarrow
v_{\rm esc}^2=\frac{2GM}{r}
\Rightarrow
r_s=\frac{2GM}{c^2}
}
\]

以及红移因子和相位前缘速度的精确判据。黑洞结构现在是完整代数链，而不是分散的几条结论。

---

## 7. 边界

本模块只证明代数与序关系，不证明：

- 完整三维流场 \(v(x)\) 的具体解；
- 曲率张量、测地线偏离与爱因斯坦场方程；
- 黑洞熵、Hawking 温度或信息悖论；
- 真实天体是否满足这里的势匹配；
- \(G,M,c\) 的微观来源。

它的作用是给出“在我们的物理学口径下，黑洞半径、视界、红移和冻结为什么是这个公式”的干净数学推导。

---

## 8. 服务器编译

本地不编译；服务器执行：

```bash
lake build ProjectionPhysics.Explorations.BlackHoleDerivation
```

结果：

- Build completed successfully (18292 jobs)
- 仅 `import Mathlib` 的 module-system 提示，无构建错误。

首次构建在视界红移算术与势展开处失败；修复 `f1d501e`、`637c3ac` 后通过。
