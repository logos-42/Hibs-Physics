---
title: defect 信号窗口：线性 defect→μ 的 3σ 可达条件
source: session
created: 2026-12-16
last_confirmed: 2026-12-16
audience: self
stage: draft
schema_version: 2
confidence: low
entity_type: claim
tags: [PES, defect, coupling, Rci, 3sigma, signal-window, formalization]
status: current
---

# defect 信号窗口：线性 defect→μ 的 3σ 可达条件

## 1. 目标

前面的线性模型已经给出：

\[
\mu(p)=\mu_{\rm base}+cD(p)
\]

现在直接攻击真实实验缺口：

\[
\boxed{
\text{扫描最大 defect 是否足以跨过 }R_{ci}\text{ 的 }3\sigma\text{ 阈值？}
}
\]

新增 Lean：

`ProjectionPhysics/Explorations/PESDefectSignalWindow.lean`

---

## 2. 零基准的线性模型

取：

\[
\mu_{\rm base}=0
\]

则：

\[
\mu(p)=cD(p)
\]

已有 3σ 判决：

\[
Pass3\sigma(\mu,\sigma)
\leftrightarrow
\tau(\sigma)<\mu
\]

其中：

\[
\tau(\sigma)=\frac{3\sigma}{1+3\sigma}
\]

所以线性模型下：

\[
\boxed{
Pass3\sigma(\mu(p),\sigma)
\leftrightarrow
cD(p)>\tau(\sigma)
}
\]

---

## 3. 需要的 defect 下限

若 \(c>0\)，则：

\[
cD(p)>\tau(\sigma)
\]

等价于：

\[
\boxed{
D(p)>\frac{\tau(\sigma)}{c}
}
\]

已证：

```lean
defect_gt_threshold_div_coupling_of_pass3σ
```

这说明实验搜索不是“只要 defect 非零”，而是：

\[
\boxed{
\text{defect 必须跨过 }\tau(\sigma)/c\text{ 的门槛。}
}
\]

---

## 4. 全参数扫描的判死上限

定义缺陷上界：

\[
DefectCap(D,D_{\rm cap})
\leftrightarrow
\forall p,\ D(p)\le D_{\rm cap}
\]

若：

\[
c\ge0,\qquad cD_{\rm cap}\le\tau(\sigma)
\]

则对任意参数点：

\[
\boxed{
\neg Pass3\sigma(\mu(p),\sigma)
}
\]

即整个参数空间没有 3σ 信号。

对应：

```lean
no_signal_of_cap_le_threshold
```

人话：

\[
\boxed{
\text{如果耦合乘最大缺陷都不过阈值，扫参再久也没有 3σ 候选。}
}
\]

---

## 5. 有信号时的两个必要条件

若某个点已经有 3σ 信号，且：

\[
D(p)\le D_{\rm cap}
\]

则必有：

\[
\boxed{
\frac{\tau(\sigma)}{c}<D_{\rm cap}
}
\]

以及：

\[
\boxed{
c>\frac{\tau(\sigma)}{D_{\rm cap}}
}
\]

也就是：

- 最大可达 defect 必须够大；
- 或耦合必须够大；
- 两者乘积必须严格超过阈值：
  \[
  cD_{\rm cap}>\tau(\sigma)
  \]

---

## 6. 真实缺口被压成两个可测量

现在的实验缺口不再是抽象的“有没有相位换能”，而是两个明确量：

\[
\boxed{
c\quad\text{和}\quad D_{\rm cap}
}
\]

判决式：

\[
\boxed{
cD_{\rm cap}>\frac{3\sigma}{1+3\sigma}
}
\]

因此下一步扫描应记录：

1. 扫描中能达到的最大 defect：\(D_{\rm cap}\)；
2. 由 R_ci 读数反解出的耦合：\(c\)；
3. 噪声：\(\sigma\)；
4. 是否越过判决线。

若：

\[
cD_{\rm cap}\le\tau(\sigma)
\]

线性 defect→μ 路线判死。

---

## 7. 边界

本模块没有证明：

- 真实 \(c\) 非零；
- 真实 \(D_{\rm cap}\) 达到门槛；
- 真实实验有 3σ 信号；
- 线性律是自然规律；
- 真实噪声 \(\sigma\)；
- 宇宙全息参数 \(q,N\)。

只证明阈值窗口和判死条件。

---

## 8. 下一步

对 \(D_{\rm cap}\) 做物理来源攻击：

\[
\boxed{
D_{\rm cap}\text{ 来自几何、频率谱还是材料响应？}
}
\]

如果能从线圈半径、间隙、频率或材料给出 \(D_{\rm cap}\) 上界，就能把判死式进一步变成纯理论预言：

\[
cD_{\rm max}^{\rm theory}\le\tau(\sigma)
\Rightarrow
\text{理论直接判死}
\]

---

## 9. 编译

```bash
lake build ProjectionPhysics.Explorations.PESDefectSignalWindow
```

结果：

- Build completed successfully
- 无 sorry / admit
