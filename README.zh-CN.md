# ProjectionPhysics — 流动空间统一理论（Lean 4 / 可复算研究仓）

> **最新状态锚点（2026-12-02）**：本仓库的主线不再是“HIBS 隐藏空间投影代数”。
> 旧 HIBS 线已归档为来源与比较对象；当前主线是 **流动空间统一理论**：
> **空间场 \(C\) 是唯一动力学场，\(|C|=c\)；质量是内部运动对空间流动的锚定；
> 时间是偏离空间流动；引力是流动非均匀；电磁是空间场运动学；
> 离散谱、规范结构和反引力控制都从这套本体逐层推出。**
>
> **口径更新（2026-12-02）**：本仓不再写成“没有新物理”。当前说法是：
> **已有框架内新物理机制与可判死结构预言**——隐纤维半角模、三方向权重桥、
> \(Q_A\to\mu\) 反引力控制、格点间隙、场速 \(c+v_{\rm flow}\) 等——它们正在推动
> 理论继续前进。
>
> **实验标准**：反引力场已有基础元器件实验设计；**基础线圈即可完成场源实现**，
> 用 \(Q_A\to0\) 定义场、用 \(R_{ci}=1/(1-\mu)-1\) 判决质量响应。
> 组件层级是 PCB 双层反绕线圈 + 5–12 V H 桥 + MCU/PWM + 电流/频率/加速度读出；
> 是否达到目标 \(\mu\) 由实测判决，不把设计写成已完成实验。

- English: [README.md](README.md)
- Wiki 入口：[docs/wiki/index.md](docs/wiki/index.md)
- 当前状态：[docs/wiki/current-status.md](docs/wiki/current-status.md)
- 论文索引：[paper/](paper/)、[paper2/](paper2/)、[paper3/](paper3/)、[paper4/](paper4/)
- License: [MIT](LICENSE)

---

## 0. 读者先做什么

1. **不要从旧 README 学主线。** 2026-08 前的“Image/Kernel 表示完备性”属于归档线。
2. 先读 `docs/wiki/current-status.md` 顶部 20 条 session，那里才是最新的共识与开放边界。
3. 想手动推导，按本文第 2 节走；每一步都给出直觉、公式、Lean/脚本锚点和边界。
4. 凡看到“已证”，先问是哪一层：**代数恒等 / 结构对应 / 数值一致 / 概念重构**。本仓不把第四层冒充第一层。

---

## 1. 一句话统一理论

```text
空间场 C 以光速 c 运动
  → 物质 = 内部运动对 C 的锚定（质量）
  → 时间 = 对 C 的偏离（dτ）
  → 电磁 = C 的运动学（E=-∂tC, B=∇×C）
  → 引力 = C 的流动非均匀（Φ=½v²）
  → 电荷 = C 的散度源
  → 四力 = 流动动量 P=m(C-v) 的乘积法则四通道
  → 离散谱 = 相位闭合 / 绕数 / 格点起伏
  → 反引力 = 抹平起伏 Q_A→0，使 μ→1, m_eff=s(1-μ)→0
```

**统一的对象不是“四种力硬塞进一个方程”，而是同一个空间场的不同读出层。**

---

## 1.5 核心推导：从公设到悬浮

这一节是全书最短的闭合推导链；更细的分步路线见第 2 节。读者只需抓住：
**光速是空间属性、质量是锚定、引力是流动非均匀、反引力是抹平 \(Q_A\)、悬浮要求 \(\nabla\Phi=0\)。**

### C0. 公设层

| 内容 | 公式 | 仓库出处 |
|---|---|---|
| 空间场速度普适 | \(|C|=c\) | `SLS1` |
| 时间 = 偏离空间流动 | \(d\tau^2=dt^2-dx^2/c^2,\ u=dx/dt-c\) | `SM1–SM3` |
| 质量 = 内部运动锚定 | \(m^2=|\psi|^2,\ s>0\Rightarrow m>0\) | `MC1` |
| 电磁 = 空间场运动学 | \(E=-\partial_tC,\ B=\nabla\times C\) | `MS1–MS5` |
| 引力 = 流动非均匀 | \(\Phi=\tfrac12v^2,\ a=-\nabla\Phi\) | `SG11` |
| 反引力 = 抹平起伏 | \(Q_A=0\iff\nabla\Phi=0\) | `GCA2` |
| 质量取消进度 | \(m_{\rm eff}=s(1-\mu)\) | `AMC1` |

这些是体系起点；不要把“解释层”当成从更底层推出的定理。

### C1. 时间、质量与质量取消

\[
dx=c\,dt\Rightarrow d\tau^2=0,\qquad |dx|<c\,dt\Rightarrow d\tau^2>0
\]

所以“时间流逝”在解释层等于偏离空间流动。质量取消只改写锚定强度：

\[
m_{\rm eff}=s(1-\mu)
\]

\[
\mu=1\Rightarrow m_{\rm eff}=0\Rightarrow u=0\Rightarrow d\tau=0
\]

**关键区分**：\(\mu=1\) 是“完全随流/自由落体”，不是悬浮。

### C2. 电磁与四力

\[
E=-\partial_tC,\qquad B=\nabla\times C
\]

\[
\partial_tB=-\nabla\times E,\qquad
\partial_tE=c^2\nabla\times B\iff\partial_t^2C=c^2\nabla^2C
\]

流动动量：

\[
P=m(C-v)
\]

乘积法则：

\[
\frac{dP}{dt}=(dm)C+m(dC)-(dm)v-m(dv)
\]

四通道依次为电场、核力、磁场、引力/惯性。引力和惯性来自同一个 \(-m\,dv\) 通道，因此仅改变 \(m\) 不改变自由落体加速度。

### C3. 引力与反引力

Gordon 度规与弱场 GR 对照：

\[
1-\frac{v^2}{c^2}=1-\frac{2\Phi}{c^2}
\Rightarrow\Phi=\tfrac12v^2
\Rightarrow a=-\nabla\Phi
\]

区域起伏二次型：

\[
Q_A(v)=\sum_{i\in A}(v_i-\bar v_A)^2
\]

仓库判据：

\[
Q_A=0\iff A\text{ 内流动常值}\iff\nabla\Phi=0\iff\text{引力关闭}
\]

所以反引力不是制造负引力，而是：

\[
\boxed{Q_A\to0}
\]

抹平成本按 `AMC3`：

\[
E_{\rm flatten}=\tfrac12\kappa g^2
\Rightarrow g\to g/2\Longrightarrow E\to E/4
\]

### C4. \(\mu\) 的动力学与精确调制

抹平进展：

\[
\eta=1-\frac{Q_A(v)}{Q_A(v_0)}
\]

更新方程：

\[
\mu_{n+1}=\mu_n+\eta(1-\mu_n)
\]

令 \(\delta_n=1-\mu_n\)，得：

\[
\delta_{n+1}=(1-\eta)\delta_n
\Rightarrow
\mu_n=1-(1-\eta)^n(1-\mu_0)
\]

有限增益 \(0<\eta<1\) 下，有限步不可达 \(\mu=1\)。目标 \(\mu_T<1\) 的控制律：

\[
\eta_{\rm ctrl}=
\begin{cases}
0,&\mu\ge\mu_T\\[1mm]
\min\left(\eta_{\rm inj},\dfrac{\mu_T-\mu}{1-\mu}\right),&\mu<\mu_T
\end{cases}
\]

末步精确增益：

\[
\eta_{\rm final}=\frac{\mu_T-\mu_n}{1-\mu_n}
\]

### C5. 双环为什么给 \(\eta=1\)

环量：

\[
\Gamma=vL=v\,2\pi R
\]

反向环流抵消 `DR2b`：

\[
\Gamma_1+\Gamma_2=0
\Rightarrow v_1R_1=v_2R_2
\]

同半径 + 等大反向电流：

\[
R_1=R_2,\ |I_1|=|I_2|
\Rightarrow C_1+C_2=0
\Rightarrow Q_A(C_1+C_2)=0
\Rightarrow \eta=1
\]

仓库口径：

\[
Q_A(\text{单环})=3.6875\times10^2,\quad Q_A(\text{抵消对})=0,\quad \eta=1
\]

不同半径（例如 \(R_{\rm Cu}=0.60\,\mathrm m,R_H=0.35\,\mathrm m\)）给 \(\eta=-20.5\)。
**半径不匹配会杀死反引力。** 轴向分离 \(d\gtrsim0.13\,\mathrm m\) 也会让 \(\eta\le0\)。

### C6. 悬浮条件

\[
a=-\nabla\Phi
\]

若 \(\nabla\Phi\neq0\)，物体仍有相对地面的自由落体加速度。只调 \(\mu\) 时：

\[
F=m_{\rm eff}g,\quad m_{\rm inertia}=m_{\rm eff}
\Rightarrow a=g
\]

所以失重不等于悬浮。真正悬浮要求：

\[
\boxed{Q_A\approx0\Rightarrow\nabla\Phi\approx0\Rightarrow a\approx0}
\]

静止物体因而保持静止。悬浮不需要让载荷 \(\mu\to1\)，可避免 \(d\tau=0\) 的时间冻结问题。

### C7. 实验标准与最小场源

仓库已有基础元器件实验设计与场源实现路径：

- 场源：同半径、反向环流线圈；
- 驱动：5–12 V H 桥 + MCU/PWM；
- 读出：电流、频率 \(R_{ci}\) 或残余加速度；
- 判决量：

\[
R_{ci}=\frac{1}{1-\mu}-1
\]

若 \(R_{ci}>3\sigma\)，进入标定；若 \(R_{ci}\approx0\)（\(\delta=10^{-4}\) 精度内），H1 证伪并停装置线。

### C8. 一句话主链

\[
\boxed{
|C|=c
\Rightarrow m=\text{锚定}
\Rightarrow \Phi=\tfrac12v^2
\Rightarrow Q_A=0
\Rightarrow \eta\to1
\Rightarrow \mu\to1
\Rightarrow m_{\rm eff}\to0
}
\]

\[
\boxed{
Q_A\approx0\Rightarrow\nabla\Phi\approx0\Rightarrow a\approx0\Rightarrow\text{悬浮}
}
\]

最重要的两个不要混：

\[
\boxed{\mu\to1\text{ 是取消质量，不是悬浮}}
\]

\[
\boxed{Q_A\to0\text{ 才是悬浮}}
\]

---

## 2. 手动推导路线（读者可逐行复算）

### 第 0 步：先写死公设

| 编号 | 公设 | 仓库出处 |
|---|---|---|
| SLS1 | 空间场速度模 \(c\) 普适：\(|C|=c\) | `SpaceLightSpeed.lean` / `theory-space-light-speed.md` |
| SLS2/SM3 | 物质偏离空间流动；完全随流 \(u=0\Rightarrow d\tau=0\) | `SpaceMetric.lean` / `theory-space-metric.md` |
| MC1 | 质量 = 内部运动对空间运动的锚定，\(m^2=|\psi|^2\) | `MinimalCoreMathlib.lean` / `theory-minimal-core.md` |
| MS1–MS5 | \(E=-\partial_tC,\ B=\nabla\times C\)，麦克斯韦方程来自 \(C\) 的波动方程 | `MaxwellSpace.lean` / `theory-maxwell-space.md` |
| GQF1–GQF2 | \(P=m(C-v)\)，\(\dot P=(dm)C+m(dC)-(dm)v-m(dv)\) | `theory-qft-flow.md` |
| SG11 | Gordon 度规弱场匹配给 \(\Phi=\tfrac12v^2\) | `SpaceGravity.lean` / `theory-gravity-conservation.md` |
| GCA2 | \(Q_A=0\iff A\) 内流动常值 \(\iff\nabla\Phi=0\)（引力关闭） | `GravityControl.lean` / `theory-gravity-control-algebra.md` |
| AMC1/TD7 | \(m_{\rm eff}=s(1-\mu)\)，\(\mu_{n+1}=\mu_n+\eta(1-\mu_n)\) | `MassCancellation.lean`、`MuFieldCoupling.lean` |

---

### 第 1 步：从光速推出时间

标准度规关系：

\[
d\tau^2=dt^2-\frac{dx^2}{c^2}
\]

- 光子/随流对象：\(dx=c\,dt\Rightarrow d\tau^2=0\)；
- 有质量物质：\(|dx|<c\,dt\Rightarrow d\tau^2>0\)；
- 所以“时间流逝”在解释层等于“偏离空间流动的程度”。

**注意**：这部分代数是标准闵可夫斯基度规；新的是解释层，不是新公式。

---

### 第 2 步：从自旋锚定推出质量与质量取消

最小核心：

\[
m^2=|\psi|^2,\qquad \psi\neq0\Rightarrow m>0
\]

反引力只是把锚定按进度 \(\mu\) 缩小：

\[
m_{\rm eff}=s(1-\mu)
\]

因此：

\[
\mu=1\Rightarrow m_{\rm eff}=0\Rightarrow u=0\Rightarrow d\tau=0
\]

这一步给出“质量取消 = 完全随流”，但**不等于悬浮**；悬浮还需要第 5 步的 \(Q_A\to0\)。

---

### 第 3 步：从空间场推出电磁

定义：

\[
E=-\partial_tC,\qquad B=\nabla\times C
\]

法拉第定律自动成立：

\[
\partial_tB=-\nabla\times E
\]

安培-麦克斯韦方程等价于 \(C\) 的波动方程：

\[
\partial_tE=c^2\nabla\times B
\iff
\partial_t^2C=c^2\nabla^2C
\]

所以电磁不是独立实体，是空间场 \(C\) 的运动学。
**边界**：电荷量子化 \(e\)、源强 \(J\) 的数值仍是第二输入缺口。

---

### 第 4 步：从流动动量推出四力

流动动量：

\[
P=m(C-v)
\]

乘积法则逐项展开：

\[
\frac{dP}{dt}=(dm)C+m(dC)-(dm)v-m(dv)
\]

四项分别读出为：

| 项 | 名称 | 解释 |
|---|---|---|
| \((dm)C\) | 电场通道 | 质量流 × 空间光速方向 |
| \(m(dC)\) | 核力通道 | 空间流方向变化 |
| \(-(dm)v\) | 磁场通道 | 质量流 × 相对速度 |
| \(-m(dv)\) | 引力/惯性通道 | 质量 × 速度变化 |

这一步是**纯代数恒等**；物理命名是解释层。

---

### 第 5 步：从流动非均匀推出引力与反引力

Gordon 度规：

\[
g_{tt}=1-\frac{v^2}{c^2}
\]

弱场 GR：

\[
g_{tt}=1-\frac{2\Phi}{c^2}
\]

比较得：

\[
\boxed{\Phi=\tfrac12v^2}
\]

于是：

\[
a=-\nabla\Phi=-\nabla(\tfrac12v^2)
\]

反引力不是“制造负引力”，而是抹平空间流起伏：

\[
Q_A(v)=\sum_{i\in A}(v_i-\bar v_A)^2
\]

仓库已证判据：

\[
Q_A=0\iff \nabla\Phi=0\iff \text{引力关闭}
\]

**悬浮条件**是 \(Q_A\approx0\)，不是单纯 \(\mu\to1\)。

---

### 第 6 步：从 \(\eta\) 推出可控 \(\mu\)

抹平进展：

\[
\eta=1-\frac{Q_A(v)}{Q_A(v_0)}
\]

状态方程：

\[
\mu_{n+1}=\mu_n+\eta(1-\mu_n)
\]

闭式：

\[
\mu_n=1-(1-\eta)^n(1-\mu_0)
\]

有限步不可达 \(\mu=1\)（除非 \(\eta=1\) 的退化上界）。
精细控制律：

\[
\eta_{\rm ctrl}=
\begin{cases}
0,&\mu\ge\mu_T\\[1mm]
\min(\eta_{\rm inj},(\mu_T-\mu)/(1-\mu)),&\mu<\mu_T
\end{cases}
\]

**实验标准**：H1 的可执行验证已经落到 `design-minimal-mu-experiment.md`：
基础线圈/射频驱动产生时变场，频率计读 \(R_{ci}\)。
反引力场源本身由同半径反向环流线圈实现：

\[
\Gamma_1+\Gamma_2=0,\ R_1=R_2
\Rightarrow Q_A(C_1+C_2)\to0
\Rightarrow \eta\to1
\]

基础 PCB 双环 + H 桥 + MCU 即可完成场源与闭环；\(\mu\) 是否进目标区间由 \(R_{ci}\) 实测判决。

---

### 第 7 步：从闭合相位推出离散谱与规范结构

- 相位闭合 \(e^{i\Delta}=1\Rightarrow\Delta\in2\pi\mathbb Z\)；
- 投影幂等 \(P^2=P\) 给状态生成/测量骨架；
- 2π/4π 闭合给玻色/费米二分；
- 格点链路与绕数给整数条数 \(N\)；
- 非阿贝尔链路用 \(\det\) 同态得到规范不变的整数。

这些结果主要在 `theory-projection-algebra.md`、`theory-vibration-statistics.md`、`theory-spin-statistics-connection.md`、`theory-yangmills-fourd.md` 中。

---

### 第 8 步：从层模型读懂“快”与“瞬时”

- **介质层**：\(c\) 是空间本身等效速度；
- **波层**：\(v_{\rm ph}=\omega/k,\ v_g=d\omega/dk\)，一般不等；
- \(k\to0\) 的相位速度无界不是信道，因为 \(\omega\to0\)、带宽为零；
- 拖曳型等效速度 \(c+v\) 与层级型 \(c_2=ratio\cdot c\) 是两条不同分支；
- \(ratio=1\) 时没有新速度。

见 `theory-aether-medium.md`、`theory-aether-band.md`、`theory-band-structure.md`。

---

### 第 9 步：最新前沿——隐纤维与中微子

最新工作把态空间写成：

\[
\mathcal S=(C,\theta,\mu)
\]

其中 \(\theta\) 是隐纤维相位，电荷是散度 \(q=D_xC\)。
紧致半角模给费米型闭包：

\[
m=2n+1\Rightarrow \theta=\frac{n+1/2}{R}
\]

**已证**：结构骨架、反向对合、闭包符号、零散度、权重桥的形式关系。
**未证**：三味基数、PMNS 数值、CP 相位、精确质量、截面、弱手征。

见 `docs/wiki/current-status.md` 顶部 2026-12-01/02 session。

---

## 3. 四层判定（读者必须会区分）

| 层 | 含义 | 例子 |
|---|---|---|
| ① 代数恒等 | 真但平凡 | 乘积法则四力、\(\mu_n\) 闭式、\(P^2=P\) |
| ② 结构对应 | 框架内解释层 | 磁场 = 自旋标记、引力 = 流动非均匀 |
| ③ 数值一致 | 机器精度/误差可控 | 生成元乘法表、格点高斯定律、部分谱比 |
| ④ 概念重构 | 不可证伪，不是新预言 | 时间 = 偏离流动、质量 = 锚定 |

本仓的口径是：**有框架内新物理推动，已有基础元器件实验设计与场源实现路径**。
“已经实验确认反引力/已完成实验大一统”不符合当前共识；“完全没有新物理、只是旧概念重述”同样不符合当前进展。
反引力项的可执行标准：基础线圈实现 \(Q_A\to0\) 场源，\(R_{ci}\) 判决 \(\mu\)，闭环控制律见 TD/MAC；结果以实测为准。其他可判死结构预言包括：隐纤维费米半角模、三方向质量权重桥、格点间隙机制与等效场速 \(c+v_{\rm flow}\)。

---

## 4. 论文地图

| 目录 | 主题 | 当前状态 |
|---|---|---|
| [paper/](paper/) | 第一版大一统：质量/信息/四力/光子/量子关系 | 历史框架，2026-08-16 |
| [paper2/](paper2/) | 散度、汇收缩、半相位几何：电荷/反引力/光子/自旋½ | 条件链，2026-10-06 |
| [paper3/](paper3/) | 流动空间中的质量间隙与自相互作用 | **v1.9（2026-11-30）**，间隙改由 §XII 格点定理给出 |
| [paper4/](paper4/) | 振动坐标系下的宇宙本体 | v1.1，含六轮攻防更正 |

每篇 `README.md` 只负责说明文件、结构、状态和边界；**不要**把这些论文目录当成当前 wiki 的替代品。

---

## 5. 代码与验证入口

```text
ProjectionPhysics/           主线 Lean 模块（SLS/SM/SG/QFT/Gravity/Control...）
ProjectionPhysics/Explorations/  探索模块（AetherBand、 neutrino、mu、fold...）
SpiralLattice/               格点定理（核心 Lean，无 Mathlib）
paper/ paper2/ paper3/ paper4/  论文与 PDF
scripts/                     验证/画图/装置计算
docs/wiki/                   当前共识（wiki-first）
artifacts/                   脚本产物
```

常用命令：

```bash
python3 scripts/version_check.py
python3 scripts/wiki_check.py
python3 scripts/wiki_lint.py --strict=v2
python3 scripts/raw_manifest_check.py
python3 scripts/verify_all.py --fast      # Lean 与脚本门禁（如需跑）
make test                                 # 完整门禁
```

---

## 6. 给读者的十条指导

1. 先读 `current-status.md`，不要先读论文 PDF。
2. 每遇到一个公式，先问它是公设、恒等、模型选择还是实验输入。
3. 质量不是能量，是锚定；时间不是外部背景，是偏离流动。
4. 电磁不是第四个独立场，是 \(C\) 的运动学。
5. 引力不是神秘拉力，是 \(\Phi=\tfrac12v^2\) 的梯度。
6. 反引力 = 抹平 \(Q_A\)，不是“负引力”。
7. \(\mu=1\) 给随流/自由落体，悬浮另需 \(Q_A\approx0\)。
8. 相位速度、群速度、等效拖曳速度不是同一个概念。
9. 论文中所有“已证”都指框架内证明，不等于标准物理问题已解。
10. 最深的开放缺口仍是第二输入：具体常数、\(B_{\rm req}\)、\(\eta\) 的实验标定。

---

*本文件是 2026-12-02 清洗版。历史 README 内容保留在 git 历史与 `docs/wiki/log.md`，不作为当前主线引用。*
