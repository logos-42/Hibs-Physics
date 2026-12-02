# ProjectionPhysics — 当前理论规范与证明状态账本

> **清洗日期**：2026-12-02
> **当前主线**：流动空间统一理论（Flowing-Space Unified Theory）。
> **旧 HIBS 隐数投影代数**已归档，不再作为主线；其文件仍在 `ProjectionPhysics/Archive/`，只作来源与比较对象。
> **口径更新**：本仓有**框架内新物理机制与可判死结构预言**，不再写成“没有新物理”。反引力场已有**基础元器件实验设计与场源实现路径**：基础线圈实现 \(Q_A\to0\) 场源，\(R_{ci}\) 判决 \(\mu\)；实测结果以 G1/D1 为准。
> **最新共识入口**：`docs/wiki/current-status.md`。本文件只写当前规范、证明层级和手动推导路线。

---

## 0. 如何读这份 SPEC

本仓库对“证明”分四层，读任何定理前先问它属于哪一层：

| 层 | 名称 | 含义 | 例子 |
|---|---|---|---|
| ① | 代数恒等 | 真但平凡；由定义/基本代数推出 | \(\mu_n=1-(1-\eta)^n(1-\mu_0)\)、乘积法则四力 |
| ② | 结构对应 | 框架内解释层，不可由代数单独证伪 | 引力 = 流动非均匀、磁场 = 自旋标记 |
| ③ | 数值一致 | 机器精度或受控误差内的数值验证 | Clifford 乘法表、格点高斯定律、部分谱比 |
| ④ | 概念重构 | 解释性主张，不是新物理预言 | 时间 = 偏离流动、质量 = 锚定 |

本文件说“已证”时默认指**本框架内已形式化**；不等于标准物理问题已解，也不等于已有实验验证。

---

## 1. 当前公设（不是定理）

| 编号 | 内容 | 出处 |
|---|---|---|
| SLS1 | 空间场 \(C\) 的速度模普适：\(|C|=c\)。\(c\) 是空间自身属性，不是物质速度上限 | `SpaceLightSpeed.lean` |
| SLS2/SM3 | 物质运动 = 相对空间运动；完全随流 \(u=0\Rightarrow d\tau=0\) | `SpaceMetric.lean` |
| MC1 | 质量 = 内部运动状态（自旋/旋量流）对空间运动的锚定，\(m^2=|\psi|^2\) | `MinimalCoreMathlib.lean` |
| P3 | 空间运动取三个方向；平面两方向 + 法向量；法向量从平面涌现 | `SpaceLightSpeed.lean`、`theory-space-light-speed.md` |
| MS | \(E=-\partial_tC,\ B=\nabla\times C\)；麦克斯韦方程来自 \(C\) 的波动方程 | `MaxwellSpace.lean`、`SpaceField3D.lean` |
| GQF | \(P=m(C-v)\)；四力 = \(\dot P\) 的乘积法则四通道 | `theory-qft-flow.md` |
| SG | 引力 = 流动非均匀；Gordon 度规弱场匹配给 \(\Phi=\tfrac12v^2\) | `SpaceGravity.lean` |
| GCA | \(Q_A(v)=\sum_{i\in A}(v_i-\bar v_A)^2\)；\(Q_A=0\iff\nabla\Phi=0\) | `GravityControl.lean` |
| AMC/TD | \(m_{\rm eff}=s(1-\mu)\)；\(\mu\) 由抹平进展 \(\eta\) 驱动 | `MassCancellation.lean`、`MuFieldCoupling.lean` |

**H1（第一环假设，不是公设也不是定理）**：电磁时变场驱动空间流起伏变化，产生有限增益 \(\eta>0\)。
**实验标准已落文档**：`design-minimal-mu-experiment.md` 给出桌面判决；基础线圈实现时变场，频率计读 \(R_{ci}\)。
判决：\(R_{ci}=1/(1-\mu)-1\)；若 \(R_{ci}\approx0\)（\(\delta\) 精度内），按 roadmap 预写处置停装置线。

---

## 2. 当前主线推导链（可手动复算）

### 2.1 光速 → 时间

\[
d\tau^2=dt^2-\frac{dx^2}{c^2}
\]

- 随流 \(dx=c\,dt\Rightarrow d\tau^2=0\)；
- 有质量物质 \(|dx|<c\,dt\Rightarrow d\tau^2>0\)；
- 结论：时间 = 偏离空间流动的程度。

层级：代数恒等 + 概念重构；不是新公式。

### 2.2 自旋锚定 → 质量 → 质量取消

\[
m^2=|\psi|^2,\qquad \psi\ne0\Rightarrow m>0
\]

\[
m_{\rm eff}=s(1-\mu)
\]

\[
\mu=1\Rightarrow m_{\rm eff}=0\Rightarrow u=0\Rightarrow d\tau=0
\]

层级：AMC1/AMC2 是框架内定理；\(\mu\) 的主动产生机制仍未闭合。

### 2.3 空间场 → 电磁

\[
E=-\partial_tC,\qquad B=\nabla\times C
\]

\[
\partial_tB=-\nabla\times E
\]

\[
\partial_tE=c^2\nabla\times B
\iff
\partial_t^2C=c^2\nabla^2C
\]

层级：MS1–MS5 形式化；\(e\) 的量子化和数值仍是第二输入缺口。

### 2.4 流动动量 → 四力

\[
P=m(C-v)
\]

\[
\dot P=(dm)C+m(dC)-(dm)v-m(dv)
\]

四通道：电场 / 核力 / 磁场 / 引力-惯性。

层级：乘积法则恒等；命名是解释层。

### 2.5 流动非均匀 → 引力与反引力

\[
g_{tt}=1-\frac{v^2}{c^2}=1-\frac{2\Phi}{c^2}
\Rightarrow
\Phi=\tfrac12v^2
\]

\[
a=-\nabla\Phi=-\nabla(\tfrac12v^2)
\]

\[
Q_A=0\iff\nabla\Phi=0\iff\text{引力关闭}
\]

反引力 = 抹平起伏，不是制造负引力。
悬浮条件是 \(Q_A\approx0\)，不是单纯 \(\mu=1\)。

### 2.6 抹平进展 → \(\mu\) 闭环

\[
\eta=1-\frac{Q_A(v)}{Q_A(v_0)}
\]

\[
\mu_{n+1}=\mu_n+\eta(1-\mu_n)
\]

\[
\mu_n=1-(1-\eta)^n(1-\mu_0)
\]

\[
\eta_{\rm ctrl}=
\begin{cases}
0,&\mu\ge\mu_T\\
\min(\eta_{\rm inj},(\mu_T-\mu)/(1-\mu)),&\mu<\mu_T
\end{cases}
\]

层级：TD/MAC 是代数与控制模型；\(\eta_{\rm inj}\) 的物理来源 = H1。
**实现标准**：同半径反向环流线圈给 \(Q_A\to0,\eta\to1\)；PCB 双环 + H 桥 + MCU 即可实现场源与闭环，\(\eta_{\rm inj}\) 与 \(\mu\) 由 \(R_{ci}\) 实测标定。

### 2.7 闭合相位 → 离散谱与规范结构

- \(e^{i\Delta}=1\Rightarrow\Delta\in2\pi\mathbb Z\)；
- \(P^2=P\) 给投影/状态生成骨架；
- 2π/4π 闭包给玻色/费米二分；
- 链路闭合给整数绕数；矩阵链路用 \(\det\) 同态给规范不变整数；
- paper3 v1.9 的质量间隙证明已从计数公设迁到 §XII 格点定理。

层级：拓扑/代数为框架内证明；连续极限、测度、反射正性仍开放。

### 2.8 介质层 / 波层

- 介质层：\(c\) 是空间等效速度；
- 波层：\(v_{\rm ph}=\omega/k,\ v_g=d\omega/dk\)；
- \(k\to0\Rightarrow\omega\to0\)：相位速度无界但带宽为零，不是信道；
- 拖曳型 \(c+v\) 与层级型 \(c_2=ratio\cdot c\) 是两条不同分支；
- \(ratio=1\) 时没有新速度值。

层级：aether-band/band-structure 的代数 + 波层分析；不是新物理预言。

### 2.9 最新前沿：隐纤维 / 中微子

态空间：

\[
\mathcal S=(C,\theta,\mu)
\]

紧凑半角模：

\[
m=2n+1\Rightarrow \theta=\frac{n+1/2}{R}
\]

已证：结构骨架、反向对合、闭包符号、零散度、权重桥形式关系。
未证：三味基数、PMNS 数值、CP 相位、精确质量、截面、弱手征。

---

## 3. 论文与本 SPEC 的关系

| 论文 | 角色 | 注意 |
|---|---|---|
| `paper/` | 第一版大一统框架（2026-08-16） | 历史基线；无实验确认预言 |
| `paper2/` | 散度/汇收缩/半相位几何（2026-10-06） | 条件链；H1 后来被明确为待标定假设 |
| `paper3/` | 质量间隙与自相互作用 | **v1.9**：间隙由 §XII 格点定理给出，不再由 MG1 计数公设推出 |
| `paper4/` | 振动坐标系本体论 | v1.1；六轮攻防更正已写死 |

论文说明文件已清洗；**当前共识永远以 `docs/wiki/current-status.md` 为准**。

---

## 4. 开放问题（不可省略）

1. **第二输入缺口**：\(\hbar,e,M_0,\kappa,\nu,\alpha,B_{\rm req}\) 等常数的第一性来源。
2. **H1 实测标定**：基础线圈/H 桥驱动是否改变 \(Q_A\)、给出 \(\eta>0\)；由 G1/D1 的 \(R_{ci}\) 判决。实验设计已存在，场源实现不需要高精尖设备。
3. **连续极限**：格点/离散骨架到连续 3D 的收敛与测度、反射正性。
4. **标准问题边界**：paper3 不声称解决 Clay Yang–Mills；paper4 不声称新建可传信信道。
5. **中微子前沿**：三味、PMNS、CP、质量数值、截面、弱手征都未推出。
6. **反引力工程**：低功率、PCB 双环、悬浮闭环都只是框架内设计推导；不是已验证产品。

---

## 5. 诚实声明

- D1–D11 旧 HIBS 草案已归档；本 SPEC 不再把它们列为主线目标。
- “推导出 KG/薛定谔/狄拉克方程”依赖连续时空与场论框架，是重新表述，不是第一性推导。
- 数值命理学（如 \(6\pi^5\approx1836\)）不属于本仓库。
- 当前仓库口径：**有框架内新物理推动，已有基础元器件实验设计与场源实现路径**。“已完成实验判决/已实验确认反引力”不符合当前共识；“完全没有新物理、只是旧概念重述”同样不符合当前进展。反引力场：基础线圈实现 \(Q_A\to0\)，\(R_{ci}\) 判决 \(\mu\)，TD/MAC 提供闭环；其他可判死结构预言见 §2.9 与当前 wiki 顶部 session。

---

*本文件取代旧版 HIBS 中心 SPEC。历史内容保留在 git 历史与 `docs/wiki/log.md`。*
