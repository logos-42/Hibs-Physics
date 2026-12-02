# paper4/ — 第四篇：振动坐标系下的宇宙本体

## 当前定位

本文是 2026-10-30 的本体论论文，现行 **v1.1**（aiXiv `aixiv.261030.000001`，
`Under Review`，公开）。它把“介质层 / 波层”分离写成框架，并用六轮攻防更正了早期解释。
它是当前**以太/波层线的新物理推动**：不是“所有快现象都已证”，而是把相位速度、群速度、介质速度、同步纤维分层，给出两条可判死的超光速分支。

**重要更正（v1.1）**：

- 撤回：“瞬时 ⇒ 不可传信”“以太 = 某个已有场换名”；
- 降级：“时间 = 非对易”只是解释层读法，不是定理；
- 群速度不能读成相速度；无质量 ≠ 无散度；
- 带数上界只在 1+1 维成立；
- 分支Ⅱ的 `ratio` 是新无量纲输入，`ratio=1` 时没有新速度。

旧 README 末尾“仍在审稿中、审阅通过后才发布”已作废：v1.1 已发布，aiXiv 状态为 Under Review。

## 文件

| 文件 | 说明 |
|---|---|
| `projection-instant-cnot-speed.tex` | 英文版：《The Ontology of the Universe in the Vibrating Coordinate Frame》 |
| `projection-instant-cnot-speed-zh.tex` | 中文版：《振动坐标系下的宇宙本体》 |
| `projection-instant-cnot-speed.pdf` / `-zh.pdf` | tectonic 编译产物 |
| `projection-physics.bib` | 参考文献 |
| `adversarial-review-cns.md` | 六轮攻防审稿记录 |
| `fig_*.png` | 来自 `artifacts/aetherband/`、`aethertime/`、`bandstructure/` 的图 |

## 结构

1. Introduction
2. Postulates
3. Layer model of the aether（AB1–AB18，两分支 / 两死线）
4. Order as the algebraic shadow of time（AT1–AT14）
5. The vibrating coordinate frame（VF1–VF10）
6. Band structure（TC1–TC6 / GD1–GD9 / ND1–ND5）
7. Assembled chain
8. Relation to the question as posed
9. Honest assessment
10. Conclusion + COI / Data availability

## 编译

```bash
cd paper4
tectonic projection-instant-cnot-speed.tex
tectonic projection-instant-cnot-speed-zh.tex
```

## 诚实边界

- 本体论主张明确标为提议；识别层不冒充定理。
- N6 定量桥 `λ²√(Q_A·N/(N−1))` 只在两支撑点族精确，一般构型不成立。
- 时间 = 非对易是解释层；“平坦 ⇒ 无质量”已由 AT11–AT14 证伪。
- GD5（群速度 = 导数）在 Lean 中是工程缺口，数值替身；维数上界只覆盖 1+1 维。
- 死法：分支Ⅰ死于 \(k=0\) 模携带时变符号；分支Ⅱ死于 `ratio` 可由公设导出或观测到第三种快因子。

## 发布

- EN：https://aixiv.science/papers/aixiv.261030.000001，v1.1，Under Review。
- ZH：按仓库规则只留仓库。
