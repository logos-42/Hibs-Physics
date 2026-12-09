# 08 场覆盖承载重构：从“底部托举”改为“体积包裹”

## 0. 为什么必须重构

之前用 \(F_{\rm cell}\) 写“单个 BLU 能托多少 kg”，这是机械推力类比，容易导向错误结论：

\[
\text{BLU 像小型发动机一样从下面顶住载荷}
\]

但在本体系里，反引力不是负重力，不是机械推力，而是：

\[
Q_A\to0
\Rightarrow
\nabla\Phi\to0
\Rightarrow
a=-\nabla\Phi\to0
\]

所以真正要设计的不是“托力”，而是：

\[
\boxed{
\text{让人、货物、设备整体处在低梯度场覆盖区内}
}
\]

静态承载不应按“每 kg 需要多少推力”理解。  
如果同一区域内所有质点都有 \(a\approx0\)，则任意质量的静止物体都可以保持静止。

---

## 1. 正确承载模型

设场覆盖区域为 \(A_{\rm field}\)，载荷与设备占据区域为 \(A_{\rm load+device}\)。

静态悬浮条件是：

\[
\boxed{
A_{\rm load+device}\subseteq A_{\rm field}
}
\]

并且区域内残余加速度满足：

\[
\max_{x\in A_{\rm load+device}}
|a_{\rm res}(x)|
=
\max_{x\in A_{\rm load+device}}
|\nabla\Phi_{\rm res}(x)|
\le a_{\rm tol}
\]

定义覆盖系数：

\[
C_{\rm cov}
=
\frac{
\operatorname{Vol}\{x\in A_{\rm field}:|\nabla\Phi_{\rm res}(x)|\le a_{\rm tol}\}
}{
\operatorname{Vol}(A_{\rm load+device})
}
\]

设计条件：

\[
\boxed{
C_{\rm cov}>1
}
\]

即合格场体积必须大于载荷+设备体积，并留姿态余量。

---

## 2. 为什么静态承载不按质量线性收费

在弱场读出中：

\[
a=-\nabla\Phi
\]

\[
F=ma=-m\nabla\Phi
\]

若场内：

\[
\nabla\Phi\approx0
\]

则：

\[
F\approx0
\]

对任意质量元都成立：

\[
dm\cdot a\approx0
\]

所以静态悬浮的结构条件是：

\[
\boxed{
\text{载荷在场内，且场足够平}
}
\]

不是：

\[
\boxed{
\text{BLU 推力大于载荷重量}
}
\]

质量进入的是：

1. 动态操控；
2. 结构承载；
3. 失效落地能量；
4. 电池与热预算；
5. 覆盖体积需求。

---

## 3. 能量账本重写

仓库有限维结果：

\[
E_{\rm flatten}=\frac12\kappa g^2
\]

工程上应按场体积写：

\[
E_{\rm flatten}
\sim
\frac12
\kappa_{\rm vol}
\int_A |\nabla v(x)|^2\,dV
\]

核心含义：

\[
\boxed{
\text{能耗主要看场体积与梯度，不直接看载荷 kg 数}
}
\]

因此：

- 同样体积下，载荷从 100 kg 增到 500 kg，静态场能耗不一定线性增加；
- 但动态加速、制动和失效落地会随质量增加；
- 若货物体积增大，则覆盖体积必须增大，能耗再上升。

---

## 4. 结构效率问题：为什么底部平台效率低

底部 BLU 阵列的问题：

```text
  人/货
 ───────
 BLU BLU BLU
```

问题：

1. 场源只在下方，覆盖体积有限；
2. 载荷上部可能不在低梯度区；
3. 需要机械承载板承担载荷；
4. 设备与载荷不在同一场内；
5. 效率更像“场垫”，不是“场舱”。

所以底部平台不是最优结构。

---

## 5. 新结构设计：场包裹 BLU

### 5.1 三明治平台

```text
  上层 BLU 环
   ┌──人/货──┐
  下层 BLU 环
```

改进：

- 上下都有 BLU；
- 载荷夹在低梯度区；
- \(C_{\rm cov}\) 提高；
- 仍保留开放平台形态。

---

### 5.2 门架 / 半环滑板

```text
    BLU
     │
  BLU┌──人──┐BLU
     └──────┘
```

改进：

- 两侧 BLU 包围人体；
- 脚底 BLU 提供底部覆盖；
- 比纯底部平台更有效；
- 仍可做成滑板形态。

---

### 5.3 全壳场舱

```text
      BLU BLU BLU
   BLU ┌──────┐ BLU
   BLU │ 人/货 │ BLU
   BLU └──────┘ BLU
      BLU BLU BLU
```

这是最干净的结构：

- BLU 分布在封闭外壳表面；
- 人和货物都在场内；
- 结构和设备也被覆盖；
- 姿态差动由壳体四周 BLU 完成；
- 不依赖底部机械托举。

\[
\boxed{
\text{壳体不是外壳装饰，而是场覆盖边界。}
}
\]

---

## 6. 设计指标重写

旧指标：

\[
F_{\rm cell}/P_{\rm cell}
\]

容易误导成“推力效率”。

新指标：

### 6.1 覆盖效率

\[
\eta_{\rm cov}
=
\frac{
\operatorname{Vol}(A_{\rm usable})
}{
\operatorname{Vol}(A_{\rm field})
}
\]

其中 \(A_{\rm usable}\) 是满足 \(a_{\rm res}\le a_{\rm tol}\) 的区域。

---

### 6.2 体积承载密度

\[
\rho_{\rm support}
=
\frac{M_{\rm payload}}{V_{\rm usable}}
\]

这是工程安全密度，不是反引力场“推力”。

---

### 6.3 最大静态载荷

\[
M_{\rm payload,max}
\approx
\rho_{\rm support}^{\rm rated}
V_{\rm usable}
-
M_{\rm device}
\]

其中 \(\rho_{\rm support}^{\rm rated}\) 必须来自：

- 场均匀性测试；
- 结构测试；
- 热测试；
- 失效落地测试。

不是从 BLU 自重推出。

---

### 6.4 动态控制预算

加速、刹车、转弯仍受质量影响：

\[
a_{\rm cmd}=\frac{F_{\rm eff}}{M_{\rm tot}}
\]

在本框架中：

\[
a_{\rm cmd}=-\nabla\Phi_{\rm cmd}
\]

所以控制权限体现为可制造的梯度差，而不是机械推力上限。

---

## 7. v0 之后的 redesign 路线

### v0：bench 单元

不变。只测：

- 电流环；
- 热；
- 局部 \(Q_A\)；
- \(R_{ci}\) 接口。

### v1：双环覆盖台

```text
上层 BLU 环 + 下层 BLU 环
```

测试：

- 配重是否进入覆盖区；
- 场残余加速度；
- 覆盖系数 \(C_{\rm cov}\)。

### v2：门架滑板

测试：

- 侧向覆盖；
- 人体重心移动；
- 低速姿态差动。

### v3：全壳场舱

测试：

- 全场覆盖；
- 设备与载荷同场；
- 受控降落；
- 载人系留。

---

## 8. 结论

\[
\boxed{
\text{之前承载逻辑的瓶颈不是 BLU 自重，而是场覆盖结构没设计好。}
}
\]

正确路线是：

\[
\boxed{
\text{从“底部阵列托举”改为“BLU 阵列包围载荷形成低梯度场舱”。}
}
\]

这样：

- 静态承载不按“每个 BLU 出多少推力”计算；
- 载荷质量主要进入动态、结构、热和失效安全；
- 效率由 \(C_{\rm cov}\)、\(\eta_{\rm cov}\)、\(a_{\rm res}\) 决定；
- 最优形态不是平台底部，而是壳体/门架场舱。
