---
title: 一个半角模 × 三方向嵌入
source: session
created: 2026-12-02
last_confirmed: 2026-12-02
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [half-mode, embedding, flavour, neutrino, formalization]
status: current
---

# 一个半角模 × 三方向嵌入

## 1. 目标

把“大候选假设”写成 Lean 结构：

\[
\boxed{
\text{一个半角紧致模}
\times
\text{三个结构方向嵌入}
}
\]

方向不用 `Fin 3`，而用 Clifford 给出的结构类型：

```lean
PlaneNormalDirection := planeX | planeY | normal
```

即：

- 两个平面方向；
- 一个涌现法向。

对应 Lean：`ProjectionPhysics/Explorations/HalfModeThreeEmbedding.lean`。

---

## 2. 已证内容

### 方向标准基

定义：

```lean
dirVector d
```

证明：

- `dot_dirVector`
- `normSq_dirVector`
- `dirVector_orthonormal`
- `dirVector_parseval`

所以三个结构方向上有正交归一完备基。

---

### 最低半角模

定义：

```lean
halfModeOnDirections c
```

把最低半角费米型模放在结构方向内部空间上。

证明：

```lean
halfModeOnDirections_fermionic
```

即：

\[
\sigma=-1
\]

---

### 嵌入包

定义：

```lean
EmbeddingPackage
```

包含：

- 连续速度 `RealSpaceVelocity c`；
- 最低半角模；
- 费米型闭合证明；
- 三方向权重。

---

### 谱与 PMNS

定义：

```lean
canonicalBasis
flavourSpectrumOf
```

质量谱模与味源都取结构方向标准基。

证明：

- `pmns_of_embedding_is_identity`
- `embedding_pmns_row_unitary`
- `modeMassSq_eq_directionWeight`

即 PMNS 重叠为恒等矩阵：

\[
U_{ab}=\delta_{ab}
\]

行单位性由 Parseval 推出。

质量模质量平方等于方向权重：

\[
m_d^2=w_d
\]

---

## 3. 解释

这一步给出最小结构骨架：

\[
\text{一个半角费米模}
\rightarrow
\text{三方向嵌入}
\rightarrow
\text{质量谱基}
\rightarrow
\text{味基}
\rightarrow
PMNS
\]

它没有写死三味数量，而是把“三”放在 Clifford 平面/法向结构里。

但当前味源与质量基重合，所以 PMNS 是恒等矩阵。  
真实混合角仍未推出。

---

## 4. 仍未推出

- 为什么味源与质量谱基不重合；
- PMNS 三个角；
- CP 相位；
- 弱手征；
- 截面；
- 绝对质量尺度。

---

## 5. 编译状态

```bash
lake build ProjectionPhysics.Explorations.HalfModeThreeEmbedding
```

结果：

- Build completed successfully
- 6421 jobs
- 无 error
- 无 sorry / admit

## 6. 文件与前置

- Lean：`ProjectionPhysics/Explorations/HalfModeThreeEmbedding.lean`
- 前置页：`theory-continuous-velocity-embedding.md`
- 关联页：`theory-hidden-fiber-spectrum.md`
