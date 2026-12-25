---
title: 球形相位共振换能器：PPT-1 的球形几何与 Q/阈值/能量估算
source: session 2026-12-25
created: 2026-12-25
last_confirmed: 2026-12-25
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [PPT-1, phase-resonance, spherical-cavity, Q, energy-ledger, design]
status: current
---

# 球形相位共振换能器：PPT-1 的球形几何与 Q/阈值/能量估算

## 0. 结论先行

- 这个项目里**没有已验证的净产能机器**。PPT-1 是「相位参量换能器/判据台」：用 \(2\omega_0\) 参量调制驱动相位→\(\mu\)，以 \(R_{ci}\) 读出；Lean 账本是
  \[
  W_{out}\le W_{pump}+\Delta U_{nonEq},
  \]
  平衡态（\(\Delta U_{nonEq}=0\)）净输出不超过泵浦，零泵浦平衡态净输出 \(\le0\)（`PhaseParametricTransducer.lean` PPT6–PPT8）。
- 球形设计可以做，而且在「表面损耗主导、固定体积」的模型下确实更好：球是固定体积下表面积最小的紧致形状，\(Q\propto V/A\)，球比同体积立方体约 **+24%** Q、比圆柱约 **+14%**；阈值 \(h_{th}=2/Q\) 因此低同比例（约 **19% / 13%**）。
- 但「更高效」要分三种意思：
  1. **Q/阈值/灵敏度**：球略好（上述 14–24%，是几何上界/估计，不是实测）。
  2. **稳态输出/输入**：几何不提高上限；被动谐振器 \(W_{out}\le W_{pump}+\Delta U\)，平衡态 \(W_{out}\le W_{pump}\)。高 Q 反而可能降低固定耦合下的提取效率；要 \(Q_c\approx Q/2\) 匹配。
  3. **净产能**：需要 \(\Delta U_{nonEq}>0\)（储存/交换非平衡自由能）或隐藏输入；球形不改变这个事实，更不能凭几何制造能量。
- 以下数字是**示意估算**（R=0.10 m、约 1.31 GHz 最低模），不是 PPT-1 的实测工作频点，也不是标定 Q/增益。

## 1. 项目现状与锚点

- `ProjectionPhysics/Explorations/PhaseParametricTransducer.lean`（PPT1–PPT33，零 sorry/admit）：
  - 阈值 \(h>4\gamma/\omega_0=2/Q\)（PPT1/PPT11–PPT16）；
  - \(R_{ci}>3\sigma\) 判据与 \(\mu\) 对应（PPT17–PPT21）；
  - 能量账本 \(W_{out}\le W_{pump}+\Delta U_{nonEq}\)、平衡态/零泵浦不净增益（PPT6–PPT8、PPT26–PPT29）。
- 硬件/图纸：`artifacts/phase_parametric_transducer/`（约 120 mm 底座、相位源/陶瓷栅/线圈/读出/控制 PCB），**原理验证装置**，不是已验证能量机器；Q、阈值、\(\theta\to\mu\) 耦合均未标定（见 `docs/wiki/log.md` 2026-12-21 条目）。
- 所以本页只做**几何/损耗/阈值/能量账本**的估算，不新增物理、不证明 \(\theta\to\mu\)，不把装置写成能源。

## 2. 球形设计方案（示意）

- 金属薄壳球，\(R=0.10\ \mathrm{m}\)（与 PPT-1 120 mm 底座同量级），壁厚 1–3 mm 铜/铝（仅示意）。
- 最低 TM/TE 模：\(f\approx 0.437\,c/R\)（球模根 \(ka\approx2.7437\)），
  \[
  f\approx 1.309\ \mathrm{GHz},\qquad \omega=8.225\times10^9\ \mathrm{rad/s}.
  \]
  模式体积 \(V=\frac43\pi R^3=4.189\ \mathrm{L}\)，表面积 \(A=4\pi R^2=1256.6\ \mathrm{cm^2}\)，\(A/V=30.0\ \mathrm{m^{-1}}\)，\(V/A=0.0333\ \mathrm{m}\)。
- 内部/壁上放相位源、\(2\omega_0\) 调制、锁相读出环；球的 TE/TM 简并给出多个模式，实际选一个模并做模式匹配；多模竞争/串扰要实测。
- 若要更低频：金属球要求 \(R\sim c/(2f)\)，100 MHz 需 ~1.5 m 直径；或用电介质球/介质加载把 \(f\) 往下拉（介质损耗/辐射/Q 需重新算）。
- 与「平面/立方体」对比：**同体积**的立方体（边 16.12 cm）与圆柱（r=8.74 cm、h=17.47 cm）；这是为了隔离「体积相同、形状不同」的效应，不是和 PPT-1 实测几何直接比较。

## 3. Q/阈值估算（表面电阻主导模型）

假设：理想金属、均匀磁场/模形因子为 1、仅表面电阻损耗、无介质/辐射/孔洞/接头损耗。则
\[
Q\approx\frac{\omega\mu_0}{2R_s}\frac{V}{A},
\qquad
R_s=\sqrt{\frac{\omega\mu_0}{2\sigma}}.
\]
（这是上界/估计：真实模形因子 \(<1\)、粗糙度/装配/介质损耗会降低 Q。）

输入：\(f=1.3091\ \mathrm{GHz}\)、\(\sigma_{Cu}=5.96\times10^7\ \mathrm{S/m}\) → \(R_s=9.31\ \mathrm{m\Omega}\)。

| 形状（相同 V=4.189 L） | 特征尺寸 | 表面积 A | A/V | Q 估计 | \(h_{th}=2/Q\) |
|---|---|---|---:|---:|---:|
| 球 R=0.100 m | 直径 20 cm | 1256.6 cm² | 30.0 m⁻¹ | 18,500 | 1.08e-4 |
| 圆柱 r=8.74 cm, h=17.47 cm | — | 1438.5 cm² | 34.3 m⁻¹ | 16,200 | 1.24e-4 |
| 立方体边 16.12 cm | — | 1559.1 cm² | 37.2 m⁻¹ | 14,900 | 1.34e-4 |

- 球/立方体 Q 比 **1.24**（球高 24%），球/圆柱 **1.145**（高 14.5%）。
- 阈值 \(h_{th}\) 因此分别低 **19%**（vs 立方体）/ **13%**（vs 圆柱）；这是在「Q 完全由表面损耗决定」下的估计。
- 若损耗主要是体积介质损耗（\(\tan\delta\) 主导），Q 与形状/体积比关系弱，球的几何优势会明显缩小甚至消失；要先做 Q 随尺寸/形状的实验判断损耗机制。
- 球的 3D 简并（\(2l+1\)）增加模式数/通道，但也增加模式竞争/串扰；「总效率」不等于「单模 Q」。

## 4. 能量/效率的账本与现实检验

- 临界耦合 \(Q_c=Q/2\)、输入 \(P_{in}=1\ \mathrm{W}\)（理想）：\(P_{circ}=2P_{in}\)，储能
  \[
  U=P_{circ}/\omega=2/\omega\approx2.43\times10^{-10}\ \mathrm{J},
  \]
  对应均匀 H 近似 \(H=\sqrt{2U/(\mu_0 V)}\approx0.30\ \mathrm{A/m}\)。
  这说明桌面 RF/相位腔在 1 W 级储能极小；要 1 J 输出（理想、无损耗）需约 1 s 泵浦/1 J 输入，几何不改变这个量级。
- 账本：\(W_{out}\le W_{pump}+\Delta U_{nonEq}\)；平衡态 \(\Delta U_{nonEq}=0\) → \(W_{out}\le W_{pump}\)；零泵浦平衡态 → \(W_{out}\le0\)。
  因此「球形更高效」若指 **输出 > 输入**，需要 \(\Delta U_{nonEq}>0\) 或额外输入；球形几何不是能量源。
- 若「效率」指提取耦合 \(\eta_c=Q_c/Q\)：
  - 固定 \(Q_c=1000\)：球 \(5.4\%\)、立方体 \(6.7\%\)（高 Q 反而降低提取）；
  - 临界耦合 \(Q_c=Q/2\)：\(\eta_c=1\)（构造定义），但需要同步匹配/阻抗；Q 越高匹配越难。
  所以「Q 高」不等于「系统效率高」。
- 参量增益/输出功率还需要未标定的增益模型（调制深度、Q、耦合、相位），本页不编造 \(P_{out}\)；只给阈值和账本。

## 5. 边界/死法

- **不证明**：\(\theta\to\mu\) 存在、PPT-1 实测 Q/阈值、球腔实际 Q、任何净产能。
- **模型依赖**：Q 公式假设表面损耗主导、模形因子 1、无介质/辐射/孔洞/接头；实际 Q 可能低得多。若实测 \(Q_{sphere}/Q_{cube}<1.1\) 或 \(h_{th}\) 不降，表面损耗主导假设不成立（体积损耗/辐射/耦合主导）。
- **几何副作用**：球腔多模/简并/串扰、 feed/相位源破壳、装配间隙、表面粗糙、热/应力；这些都可能抵消 14–24% 的几何增益。
- **能量审计**：若稳态测到 \(W_{out}>W_{pump}\)，先查（a）隐藏泵浦/电源/热、（b）\(\Delta U_{nonEq}\) 储能、（c）传感器/校准/重复计数；不要直接解释为免能量。账本是 Lean 里的条件式，不是实验已证。
- **xchat/其他平台**：无关；本页只讲 PPT-1 几何/能量账本。

## 6. 下一步（可判死实验）

1. 同体积/同频做 球 vs 立方体（必要时用介质/feed 调频），测单模 Q、\(R_{ci}\)、\(h_{th}\)（开/关对照），至少 3 批/盲测。
2. 改变 R（固定 f 用介质/feed）检验 \(Q\propto V/A\) 的表面损耗预测；若 Q 不随 \(V/A\) 变，转向介质/辐射/耦合损耗。
3. 扫 \(Q_c\) 找临界耦合，测提取效率与 \(W_{out}/W_{pump}\) 逐脉冲账本；记录 \(\Delta U\)（电感/电容/热）。
4. 预判：若球只带来 <10% Q 增益或阈值无改善，几何方案不值得放大；若稳态净输出>泵浦，先审计账本/传感器，不进入放大。

## 7. 验证/文件

- 本页为 wiki 设计/估算，未改 Lean/代码；未引入新物理或新预言。
- 数字用 Python 计算（球/圆柱/立方体同体积、\(R_s\)、\(Q\)、\(h_{th}\)、U/H），公式与输入见上表；未跑硬件。
- 提交前跑 `wiki_check.py`、`wiki_lint.py --strict=v2`、`supersede_check.py`；改 `log.md`/`current-status.md` 并按仓库纪律 commit（只 add 相关文件）。

> 诚实一句：球形让「紧致体积下的表面损耗」变小一点，阈值/灵敏度可能好一点；它不让被动谐振器突破能量账本，也不让未标定的 \(\theta\to\mu\) 变成真。
## 8. 3D 模型与渲染产物（2026-12-25 追加）

- 生成器：`artifacts/phase_parametric_transducer/src/gen_sphere.py`（sculta，单位 mm）；标注：`src/annotate_sphere.py`。
- 模型三套（均 R=100 mm、壁厚 3.5 mm、球心 z=140 mm）：
  - `sphere_transducer.sculta` / `.glb`：闭合球壳整机（1540 部件，铜壳 + 赤道法兰 16 螺栓 + 顶部玻璃窗 + 3 径向端口 + 内部谐振环/内外调制绕组/读出环/相位源 + 底座与控制 PCB）。
  - `sphere_transducer_cutaway.sculta` / `.glb`：去掉 +X 半边球壳的剖切图（1500 部件），内部结构可见。
  - `sphere_transducer_exploded.sculta` / `.glb`：上半球抬 90 mm 的爆炸图（1524 部件）。
- 渲染（服务器 A100，Three.js PBR + Playwright 无头 Chromium / SwiftShader，1400×1400）：
  `sphere_iso.png`、`sphere_front.png`、`sphere_top.png`、`sphere_cutaway_iso.png`、`sphere_cutaway_front.png`、`sphere_exploded_iso.png`、`sphere_principle_annotated.png`。
- 说明：几何/渲染示意，不是加工图；Q/阈值/能量账本数字仍为第 3–4 节估算，未标定。
