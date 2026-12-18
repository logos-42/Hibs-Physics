---
title: 双缝实验、退相干与多分支表示的有限维代数
source: session
created: 2026-12-18
last_confirmed: 2026-12-18
audience: self
stage: draft
schema_version: 2
confidence: medium
entity_type: claim
tags: [quantum, double-slit, interference, decoherence, many-worlds, born-rule]
status: current
---

# 双缝实验、退相干与多分支表示

对应 Lean：`ProjectionPhysics/Explorations/QuantumBranching.lean`

这一页只处理有限维代数内核，不把解释层写成物理事实。

---

## 1. 双缝：不是“粒子走哪条路”，而是两条振幅相加

设两个缝对应的相位振幅为：

\[
z_1=e^{i\phi_1},\qquad z_2=e^{i\phi_2}.
\]

屏幕上的强度不是两个强度简单相加，而是：

\[
P=|z_1+z_2|^2
=|z_1|^2+|z_2|^2+2\mathrm{Re}(z_1\bar z_2).
\]

对单位相位振幅：

\[
\boxed{
|z_1+z_2|^2=2+2\cos(\phi_1-\phi_2).
}
\]

这就是明暗条纹：

- \(\phi_1-\phi_2=0\)：同相，\(P=4\)，亮纹；
- \(\phi_1-\phi_2=\pi\)：反相，\(P=0\)，暗纹。

人话比喻：

> 双缝不是“粒子偷偷选了一条路”，而是两条可能性像水波一样叠加。  
> 波峰叠波峰变亮，波峰叠波谷变暗。

---

## 2. 哪条缝信息 = 干涉项被削弱

如果外界能区分“走了哪条缝”，两条路径的环境状态变得可区分，干涉项被退相干参数 \(\eta\) 乘住：

\[
P(\eta)=|z_1|^2+|z_2|^2+2\eta\,\mathrm{Re}(z_1\bar z_2).
\]

- \(\eta=1\)：完全相干，条纹最大；
- \(\eta=0\)：完全退相干，交叉项消失，屏幕变成两道普通亮带。

对单位相位振幅：

\[
\boxed{
P(\eta)=2+2\eta\cos(\phi_1-\phi_2).
}
\]

Lean 已证：

```lean
decoherence_kills_fringes
```

即 \(\eta=0\) 时 \(P=2\)，与相位差无关。

人话比喻：

> 没看路径时，两条“可能性”能互相干涉；  
> 一旦路径信息被环境记下来，就像给两条路分别贴了不同标签，波形不再互相抵消。

---

## 3. Born 权重

给两个复振幅 \(a,b\)，Born 权重是：

\[
p_A=\frac{|a|^2}{|a|^2+|b|^2},
\qquad
p_B=\frac{|b|^2}{|a|^2+|b|^2}.
\]

已证：

\[
\boxed{
p_A+p_B=1
}
\]

（分母非零时）。

这就是“概率从振幅模方来”的有限维代数版本。

---

## 4. 多分支表示与坍缩表示：预测完全相同

多世界/多分支说法：

> 测量后不是只剩一个结果，而是两个分支都存在，权重分别是 \(p_A,p_B\)。

坍缩说法：

> 测量后随机选一个结果，概率分别是 \(p_A,p_B\)。

在本模块里，两种说法给出同一个分布：

\[
\text{branchWorlds}(a,b)
=
\text{collapseOutcome}(a,b)
=
(p_A,p_B).
\]

对应：

```lean
branchWorlds_eq_collapseOutcome
```

期望值也完全相同：

\[
p_A v_A+p_B v_B.
\]

对应：

```lean
branch_expectation_eq_collapse_expectation
\]

所以：

\[
\boxed{
\text{在有限维 Born 概率层面，多分支与坍缩不是两套不同预测，而是同一套预测的不同解释。}
}
\]

人话比喻：

> 坍缩说：骰子最后只停在一面。  
> 多分支说：所有面都停了，只是你处在其中一面。  
> 但如果每一面的权重一样，那你能算出来的统计结果完全一样。

---

## 5. 相位振动物理学怎么看

在我们的口径里：

\[
\boxed{
\text{波粒二象性不是粒子“有时是波有时是球”，而是相位闭合结构的不同读出。}
}
\]

双缝：

- 波侧：相位振幅在两条路径上叠加；
- 粒子侧：屏幕点状命中是局域读数；
- 退相干：环境记录了路径相位，交叉项消失。

多分支：

- 不是凭空复制物质；
- 是相位闭合结构在测量相互作用后分成多个可区分扇区；
- 每个扇区有 Born 权重；
- 扇区之间因环境正交而不再干涉。

对应关系：

\[
\boxed{
\text{分支} \leftrightarrow \text{相位闭合扇区},\qquad
\text{权重} \leftrightarrow \text{振幅模方},\qquad
\text{退相干} \leftrightarrow \text{扇区相位不可再相干叠加}.
}
\]

---

## 6. 边界

本模块证明：

- 双缝干涉公式；
- 退相干参数对交叉项的削弱；
- Born 权重归一化；
- 多分支与坍缩在概率/期望值上等价。

不证明：

- 多重宇宙本体存在；
- 测量问题的全部解释；
- Born 规则的深层来源；
- 真实环境态如何具体给出 \(\eta\)；
- 连续空间中的完整衍射积分。

---

## 7. 服务器编译

本地不编译；服务器执行：

```bash
lake build ProjectionPhysics.Explorations.QuantumBranching
```

结果：

- Build completed successfully (18294 jobs)
- 仅 module-system 提示，无构建错误。

修复记录：`55c6d86` 闭合复数模方与 Born 分母证明；`a4999ce` 分离分母展开；`ac38005` 移除多余 `ring` 后通过。
