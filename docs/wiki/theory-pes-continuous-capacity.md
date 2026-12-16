---
title: 连续相位不能被有限容量单射编码
source: session
created: 2026-12-16
last_confirmed: 2026-12-16
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [PES, phase, capacity, continuous, no-go, formalization]
status: current
---

# 连续相位不能被有限容量单射编码

## 1. 目标

上一轮证明闭包符号不区分 m=1 与 m=3。

本轮继续攻更底层：

\[
\boxed{
\text{每层相位若是连续实数，能否用有限槽 }q\text{ 忠实编码？}
}
\]

新增 Lean：

`ProjectionPhysics/Explorations/PESContinuousNoFiniteCapacity.lean`

---

## 2. 结论一：有限 q 槽不能忠实区分实相位

对任意 \(q\)：

\[
\boxed{
\neg\exists f:\mathbb R\to Fin\,q,\quad f\text{ 单射}
}
\]

已证：

```lean
no_injective_real_to_fin
```

人话：

\[
\boxed{
\text{任何有限槽划分都会把至少两个不同实相位压进同一个槽。}
}
\]

这里不是“近似误差”问题，而是信息论上的碰撞：连续实数相位永远比有限 \(q\) 槽多。

---

## 3. 结论二：连续 N 层相位不能注入有限状态空间

若每层相位是实数，N 层完整相位状态是：

\[
(\mathbb R)^N \simeq Fin\,N\to\mathbb R
\]

对任意非空有限类型 \(\alpha\)，已证：

\[
\boxed{
\neg\exists f:(Fin\,N\to\mathbb R)\to\alpha,\quad f\text{ 单射}
}
\]

形式化：

```lean
no_injective_continuous_nested_to_finite
```

证明思想：有限目标大小为 \(K\)，则连续相位空间至少能取出 \(K+1\) 个不同状态（取常值相位 \(0,1,\dots,K\)）；若存在单射，就会得到 \(K+1\le K\) 的矛盾。

---

## 4. 对符号嵌套容量的直接含义

特别地：

\[
\boxed{
\neg\exists f:(Fin\,N\to\mathbb R)\to SignNestedState(N),
\quad f\text{ 单射}
}
\]

对应：

```lean
no_injective_continuous_phase_to_sign_nested
```

同样，对任意有限 \(q\)：

\[
\boxed{
\neg\exists f:(Fin\,N\to\mathbb R)\to Fin\,(q^N),
\quad f\text{ 单射}
}
\]

对应：

```lean
no_injective_continuous_phase_to_finite_slots
```

所以：

\[
\boxed{
2^N\text{ 或 }q^N\text{ 只是离散粗粒化模型的容量，不是连续相位的容量。}
}
\]

---

## 5. 这轮真正攻击了什么

前面全息容量界：

\[
L^d\le2^N
\]

以及最小能量预算：

\[
E_{\rm tot}\ge
\frac{\hbar c}{2R}\frac{N_{\min}(N_{\min}-1)}2
\]

都建立在“每层只保留 1 bit 闭包符号”的离散模型上。

本轮证明：

\[
\boxed{
\text{如果每层保留完整实相位，那么有限状态容量界根本不适用。}
}
\]

因为完整相位到有限符号状态的映射必然有碰撞；\(q\) 不是从连续性自动得到的，而是外加的离散化/商化选择。

---

## 6. 要恢复有限容量必须补的物理机制

必须额外给出以下之一：

1. **相位离散化**：存在最小相位步长或量子化条件；
2. **物理等价商**：两个相位在物理上真正不可区分；
3. **粗粒化截断**：观察分辨率有限，只保留 \(q\) 个扇区；
4. **拓扑扇区化**：闭包只依赖某个离散绕数/奇偶，而完整相位自由度被动力学固定或不可观测。

没有这些，\(q\) 只能是人为选择的模型参数，不能声称是自然容量。

---

## 7. 边界

没有证明：

- 自然相位连续；
- 自然相位离散；
- 真实相位自由度的数量；
- 真实全息编码采用符号或连续相位；
- 真实宇宙容量界。

只证明：

\[
\boxed{
\text{连续相位到任何有限容量的单射都不可能。}
}
\]

---

## 8. 下一步

下一刀应攻“物理等价商”或“相位量子化”的来源：

\[
\boxed{
\text{什么机制使连续相位只剩有限个物理可区分状态？}
}
\]

候选：

- 紧致圆的绕数离散化是否也把角变量离散化？
- 能量截断是否限制可占据相位扇区？
- 测量/粗粒化是否只允许有限分辨率？
- 闭包缺陷是否锁定连续相位自由度？

如果都推不出，则有限 \(2^N\) 容量必须明确标注为“符号粗粒化模型容量”，不能冒充完整相位容量。

---

## 9. 服务器编译

本地不编译；服务器执行：

```bash
lake build ProjectionPhysics.Explorations.PESContinuousNoFiniteCapacity
```

结果：

- Build completed successfully (6624 jobs)
- 仅 module-system 提示警告，无构建错误。
