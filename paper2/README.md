# paper2/ — 第二篇：散度、汇收缩与半相位几何

## 当前定位

本文是 2026-10-06 的专题论文，写的是四条**条件链**：电荷 = 流散度、加速电荷 → 时变场、汇收缩 = 抹平、半相位几何 → 自旋 ½。它依赖第一篇的流动空间语言，但不替代当前 wiki。

当前主线补充：H1（电磁时变场驱动 \(Q_A\) 变化并给出有限 \(\eta>0\)）后来被收编为**待 G1/D1 标定的假设**，不是已证物理；反引力工程线（双流环、\(\mu\) 控制、\(Q_A\) 闭环）见 `theory-mu-active-axiom.md`、`design-two-flow-ring-gravity.md` 和当前根 README。

## 文件

| 文件 | 说明 |
|---|---|
| `projection-sink-photon.tex` | 英文版：《Divergence, Sink Contraction, and the Half-Phase Geometry: Charge, the Antigravity Field, the Photon, and Spin 1/2 from Flowing Space》 |
| `projection-sink-photon-zh.tex` | 中文版：《散度、汇收缩与半相位几何：流动空间中的电荷、反引力场、光子与自旋 1/2》 |
| `projection-sink-photon.pdf` / `-zh.pdf` | tectonic 编译产物 |
| `projection-physics.bib` | 参考文献 |
| `excellent-paper-patterns.md` | 写作模式清单（工具性文件，不是理论声明） |

## 结构

1. Introduction
2. Postulates（SLS / 三方向锚定 / 四力）
3. Charge as flow divergence（CF1–CF5）
4. Accelerated charge ⇒ field varies; nuclear channel（CR1–CR2）
5. Convergence as flattening: sink contraction（CR7–CR10）
6. Half-phase geometry: spin ½（CS1–CS5）
7. Device application: two-flow-ring optimisation
8. Numerical verification
9. Honest assessment

## 编译

```bash
cd paper2
tectonic projection-sink-photon.tex
tectonic projection-sink-photon-zh.tex
```

## 诚实边界

- 光子链是**条件链**：若抹平发生，则光子边界成立；不声称从公设直接推出真实光子产生率。
- \(\lambda,\delta,\epsilon\) 是输入；连续 3D 对应未形式化。
- 自旋统计定理仍是“半条”（闭包相位已证，场算符反对易未推）。
- 双流环的 \(\mu\) 主动产生机制仍需按 H1/G1-D1 实测标定；但**基础线圈场源与桌面判决已有实验设计**：同半径反向环流给 \(Q_A\to0\)，\(R_{ci}\) 判决 \(\mu\)。
- 本文给出的是**框架内新物理机制的条件链**（散度 → 汇收缩/抹平 → 反引力/光子）；基础元器件即可实现场源，不能写成“没有新物理”，也不能把设计写成“已实验验证”。
