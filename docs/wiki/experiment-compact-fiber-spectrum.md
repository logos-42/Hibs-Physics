---
title: 紧致半角模谱验证：第一轮反复实验
source: session
created: 2026-12-02
last_confirmed: 2026-12-02
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: protocol
tags: [experiment, compact-fiber, half-angle, neutrino, spectrum, falsification]
status: current
---

# 紧致半角模谱验证：第一轮反复实验

## 1. 验证对象

从最干净假设开始：

\[
\text{中微子隐纤维}
=
\text{紧致圆上的半整数绕数费米型振动模}
\]

并测试三个结构后果：

1. 半整数绕数谱是否收敛到连续半整数波数；
2. 同一半角模三方向嵌入是否给三重低激发；
3. 质量比是否只能由各向异性权重给出，还是结构本身能预言。

脚本：`scripts/compact_fiber_spectrum_scan.py`（本地忽略）  
产物：`artifacts/compact_fiber_spectrum/report.json` 与 `report_8/16/64.json`（本地忽略）。

## 2. 半整数谱连续极限

离散反周期 Laplacian 本征值：

\[
\lambda_m(N)=4\sin^2\left(\frac{\pi(m+1/2)}{N}\right)
\]

连续对照：

\[
\lambda_m \approx \left((m+1/2)\frac{2\pi}{N}\right)^2
\]

N=32 的相对误差：

| mode | relative error |
|---:|---:|
| 0 | 0.000803 |
| 1 | 0.007208 |
| 2 | 0.019919 |
| 3 | 0.038742 |

随 N 增大误差下降。  
结论：**半整数绕数谱结构成立。**

---

## 3. 三方向嵌入给三重低激发

取三方向权重相等：

\[
w_x=w_y=w_z
\]

低激发谱显示第一激发态严格三重简并：

```text
first_excited_degeneracy = 3
```

这支持：

\[
\boxed{
\text{同一半角模在三个空间方向上的嵌入，能结构性给出“三”。}
}
\]

但这还不是三味；只是三重结构可能性。

---

## 4. 质量比与各向异性

单量子三重态的能量差为：

\[
E_i-E_x=(w_i-w_x)(\lambda_1-\lambda_0)
\]

因此：

\[
\frac{\Delta_{21}}{\Delta_{31}}
=
\frac{w_y-w_x}{w_z-w_x}
\]

扫描结果：

| 权重 \((w_x,w_y,w_z)\) | \((E_y-E_x)/(E_z-E_x)\) |
|---|---:|
| (1, 1, 1) | 未定义：完全简并 |
| (1, 0.9, 0.5) | 0.200 |
| (1, 0.985, 0.5) | 0.030 |
| (1, 0.97, 0.5) | 0.060 |
| (1, 0.6, 0.2) | 0.500 |
| (1, 0.5, 0.03) | 0.5155 |

观察上 \(\Delta m_{21}^2/|\Delta m_{31}^2|\approx0.03\)，确实可由权重 \((1,0.985,0.5)\) 产生。

但这不是预言，因为权重本身没有被推导。

---

## 5. 判死结论

| 假设环节 | 结果 |
|---|---|
| 半整数绕数费米型谱 | 通过 |
| 三方向嵌入给三重低激发 | 通过 |
| 各向异性可产生 0.03 比值 | 通过 |
| 各向异性权重由结构推出 | 未通过；目前仍是自由参数 |
| 完整三味映射 | 未通过；只是三重结构 |
| CP 相位 | 未测试；纯规范下已知无信号 |
| 弱手征 | 未测试 |

最重要的判死结论：

\[
\boxed{
\text{最干净模型本身给三重结构，但不给质量比；质量比来自未解释权重。}
}
\]

所以下一轮不能继续调权重，而必须推导权重。

---

## 6. Lean 形式化验证

脚本结果已进一步写成 Lean 模块：

`ProjectionPhysics/Explorations/CompactFiberSpectrumValidation.lean`

已证：

- `not_even_two_mul_add_one`；
- `odd_mode_closure_sign`：奇数绕数 \(m=2n+1\) 给 \(\sigma=-1\)；
- `odd_mode_wavenumber`：半整数波数 \((n+1/2)/R\)；
- `equal_weights_triplet`：三方向等权时单量子激发三重简并；
- `gap_ratio`：
  \[
  \frac{E_y-E_x}{E_z-E_x}
  =
  \frac{w_y-w_x}{w_z-w_x}
  \]
- `example_gap_ratio`：权重 \((1,0.985,0.5)\) 给 \(0.03\)；
- `mass_ratio_not_from_half_mode_only`：明确登记质量比不是半角模单独推出的。

`lake build ProjectionPhysics.Explorations.CompactFiberSpectrumValidation` 成功，6377 jobs，无 sorry/admit。

## 7. Q_A 权重判死证明

新增 Lean 模块：

`ProjectionPhysics/Explorations/QAWeightDerivation.lean`

它回答“权重能否从纯 \(Q_A\) 方差推出”：

- 对零均值方向 \(v\)，证明 \(QA(v)=\|v\|^2\)；
- 归一化方向权重：
  \[
  w(v)=\frac{QA(v)}{\|v\|^2}=1
  \]
- 任意三个方向权重必为：
  \[
  w_x=w_y=w_z=1
  \]
- 因而：
  \[
  w_z-w_x=0
  \]
  质量比公式的分母消失；
- 证明等权下：
  \[
  E_z=E_x
  \]
  无质量劈裂。

判死结论：

\[
\boxed{
\text{纯 }Q_A\text{ 方差不能推出 }0.03\text{ 质量比；必须新增各向异性几何前提。}
}
\]

`lake build ProjectionPhysics.Explorations.QAWeightDerivation` 成功，6381 jobs，无 sorry/admit。

## 8. 下一步

从“权重自由”转向“权重由额外各向异性几何给出”：

1. 定义三方向 \(Q_A\) 二阶变分；
2. 从格点方向耦合推出 \(w_x,w_y,w_z\)；
3. 检查是否自然接近 \((1,0.985,0.5)\)；
4. 若不接近，则该具体嵌入死；
5. 若接近，再接 PMNS 重叠与 CP holonomy。

## 9. 诚实边界

本轮验证只是结构可行性测试。  
它没有推出中微子质量、PMNS 角度或 CP 相位。  
脚本和报告均为本地忽略产物，未提交。
