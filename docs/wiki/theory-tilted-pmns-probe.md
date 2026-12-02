---
title: 倾斜 PMNS 判死：纯倾斜只给二维旋转
source: session
created: 2026-12-02
last_confirmed: 2026-12-02
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [PMNS, tilt, flavour, neutrino, no-go, formalization]
status: current
---

# 倾斜 PMNS 判死：纯倾斜只给二维旋转

## 1. 目标

测试最干净线索：

\[
\text{味源基与质量谱基的相对旋转是否只由平面倾斜 }\phi\text{ 给出？}
\]

模型：

- 质量基：结构方向标准基 \((e_x,e_y,e_n)\)；
- 味源：
  \[
  s_x=\cos\phi\,e_x+\sin\phi\,e_y
  \]
  \[
  s_y=-\sin\phi\,e_x+\cos\phi\,e_y
  \]
  \[
  s_n=e_n
  \]

对应 Lean：`ProjectionPhysics/Explorations/TiltedPMNSProbe.lean`。

---

## 2. 已证结果

### 味源正交归一

证明：

```lean
tiltedSource_orthonormal
```

即味源基仍是正交归一基。

### PMNS 行单位性

证明：

```lean
tilted_pmns_row_unitary
```

仍由 Parseval 推出。

### 平面二维旋转块

证明：

```lean
tilted_pmns_2x2
\]

得到：

\[
U_{xx}=\cos\phi,\quad U_{xy}=\sin\phi
\]

\[
U_{yx}=-\sin\phi,\quad U_{yy}=\cos\phi
\]

### 第三方向严格退耦

证明：

```lean
tilted_pmns_third_decouples
```

得到：

\[
U_{nx}=U_{ny}=0,\qquad U_{nn}=1
\]

\[
U_{xn}=U_{yn}=0
\]

---

## 3. 判死结论

\[
\boxed{
\text{纯平面倾斜只给 }x/y\text{ 二维旋转，不能给第三味混合。}
}
\]

也就是说：

- 倾斜可以解释 \(x/y\) 平面内的相对旋转；
- 但不能产生第三方向与平面方向的混合；
- 因此真实 \(\theta_{13}\) 型混合若存在，不能只靠这个倾斜模型。

判死账本：

```lean
TiltOnlyGivesThirdMixing := False
```

---

## 4. 下一步含义

第三混合和 CP 相位需要额外结构，最自然是：

\[
\boxed{
\text{非平凡 holonomy / hidden bundle defect}
}
\]

或者味源耦合本身在第三方向上不再等于结构标准基。

---

## 5. 仍未推出

- PMNS 三个角；
- CP 相位；
- 弱手征；
- 截面；
- 绝对质量尺度。

---

## 6. 编译状态

```bash
lake build ProjectionPhysics.Explorations.TiltedPMNSProbe
```

结果：

- Build completed successfully
- 6423 jobs
- 无 error
- 无 sorry / admit

## 7. 文件与前置

- Lean：`ProjectionPhysics/Explorations/TiltedPMNSProbe.lean`
- 前置页：`theory-half-mode-three-embedding.md`
- 关联页：`theory-neutrino-clean-path.md`
