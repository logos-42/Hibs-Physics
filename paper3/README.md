# paper3/ — 第三篇：流动空间中的质量间隙与自相互作用

## 当前定位

本文经历 v1.6 → v1.9，是当前**质量谱/间隙线的新物理推动**：不是标准 Yang–Mills 问题已解，而是在流动空间公设下给出一条可判死的无循环机制。
**现行 v1.9（2026-11-30，aiXiv `aixiv.261008.000006`，record id 2116，Under Review）** 的关键修正是：

> **质量间隙不再由计数公设 \(m^2=NM_0^2\) 推出。**
> 证明改由 §XII 的螺旋散度格点给出：散度 + 整数通量 + 高斯定律 + 强耦合能量
> \(\Rightarrow\) 无散度构型能量 \(\in\{0,4,6,\dots\}\) \(\Rightarrow\) \(\Delta=2g^2/a\)，并给出弦定理。

这条链**不出现 \(N\)，也不出现 \(M_0\)**。MG1 已降级为“只用于经验阶梯的质量识别”，不能继续写成间隙证明的公设。

## 文件

| 文件 | 说明 |
|---|---|
| `projection-yangmills-gap.tex` | 英文版：《Counting, Not Confinement: The Yang–Mills Conjecture in the Flowing-Space Gauge Theory》（现行标题以 aiXiv 记录为准） |
| `projection-yangmills-gap-zh.tex` | 中文版：《流动空间中的质量间隙与自相互作用：离散性、非对易性与格点杨—米尔斯结构》 |
| `projection-yangmills-gap.pdf` / `-zh.pdf` | v1.9 tectonic 编译产物（英文 45 页 / 中文 25 页，零 error、零缺字形） |
| `projection-physics.bib` | 参考文献 |
| `adversarial-review-round1.md` | 第一轮对抗性审稿记录 |

## 结构

1. Introduction
2. Postulates（流动空间 / 质量识别 / 电荷 = 散度 / 四力 = 莱布尼茨分解）
3. Mass identification: counting law as bookkeeping only
4. Self-interaction（YM1–YM3b）
5. Lattice Yang–Mills（CA3–CA6）
6. Continuum as intrinsic sampling
7. Continuum-limit mechanism（CA8–CA10）
8. Strict estimates（L1–L3）
9. Assembled chain（CA7/CA10）
10. Relation to the Yang–Mills problem as posed
11. The count comes from the field（LT1–LT6 / NA1–NA7 / CS1–CS7）
12. The spiral-divergence lattice（GP1–GP4 / HC1–HC2，v1.7 起）
13. Adversarial audit（v1.7 起）
14. Honest assessment
15. Conclusion + 开放问题

## 编译

```bash
cd paper3
tectonic projection-yangmills-gap.tex
tectonic projection-yangmills-gap-zh.tex
```

## 诚实边界（必须保留）

- **框架内已答、标准 Clay 表述未解**：没有测度 / 反射正性 / 严格 \(a\to0\) 连续极限；不声称禁闭、重整化、Wightman/OS 公理。
- `m ∝ N` 与经验阶梯假设 `m² ∝ N` 不可同真；阶梯拟合 χ²≈19.6/5，随机谱可追平。
- 紧致角 ⇒ 整数通量借用了标准量子力学，本仓未形式化。
- 格点是正则化，不是被测空间结构；与 LHAASO 洛伦兹界相差约 \(10^{11.5}\)。
- `M₀`、`λ`、抹平动力学仍是输入；磁场项、弱耦合、SU(3) 未做。

## 发布状态

- 现行：v1.9，record id 2116，PDF 与站上逐字节一致。
- v1.8（2115）：无循环版；v1.7（2114）：§XII + §XIII；旁支 `aixiv.261101.000006` 已设隐私，不能作为引用源。
- 中文版只留仓库，不推 aiXiv。
