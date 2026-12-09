# 07 原型 v0：Bench 场源与闭环验证单元

## 0. v0 的定位

v0 不是悬浮器，不是载人设备，也不是完整 BLU 阵列。

\[
\boxed{
v_0=\text{单个 BLU 的 bench 验证单元}
}
\]

v0 只验证四件事：

1. 同半径反向双线圈可实现；
2. H 桥/PWM 能稳定驱动线圈电流；
3. 电流、电压、温度、姿态/残余加速度可读；
4. 具备外接 \(R_{ci}\) 诊断接口。

v0 不验证：

- 悬浮；
- 载人；
- 平移；
- 转弯；
- 刹车；
- 失效落地；
- PMNS / 中微子数值。

---

# 1. 结构拓扑

## 1.1 串联反绕双线圈

```text
OUT_A ── L1(↻) ──●── L2(↺) ── OUT_B
```

约束：

\[
R_1=R_2
\]

\[
s_1=-s_2
\]

其中 \(s_i\) 是绕向符号。

若：

\[
\Gamma_i=k_\Gamma\,N_i\,s_i\,I_i
\]

串联时：

\[
I_1=I_2=I,\qquad N_1=N_2=N
\]

则：

\[
\Gamma_1+\Gamma_2
=
k_\Gamma N(s_1I+s_2I)
=
0
\]

所以 v0 用**串联反绕**强制实现：

\[
\boxed{
\Gamma_1+\Gamma_2=0
}
\]

这是 v0 最简单的场源不变量。

---

## 1.2 等效电感

串联反绕耦合线圈的等效电感：

\[
L_{\rm eq}=L_1+L_2-2M
\]

其中：

\[
M=k\sqrt{L_1L_2},\qquad 0\le k\le1
\]

若 \(L_1=L_2=L\)，则：

\[
L_{\rm eq}=2L(1-k)
\]

工程含义：

- 耦合越强，\(L_{\rm eq}\) 越小；
- 电流上升更快；
- 电流纹波更敏感；
- 必须实测 \(L_{\rm eq}\)，不能假设。

---

# 2. 电路原理图

## 2.1 主功率回路

```text
             +VIN (5–12 V bench)
                    │
              Reverse Protect
                    │
                  FUSE
                    │
                   TVS
                    │
                  Cbulk
                    │
        ┌───────────┴───────────┐
        │                       │
       Q1                      Q2
   PWM_A                   PWM_B
        │                       │
        ├── OUT_A ─ L1↻ ─●─ L2↺ ─ OUT_B ──┤
        │                                  │
       Q3                                 Q4
   PWM_A'                              PWM_B'
        │                                  │
        └───────────┬──────────────────────┘
                    │
                Rsense
                    │
                   GND
```

H 桥双极性驱动时：

\[
V_{AB}\approx(2D-1)V_{\rm BUS}
\]

其中：

- \(D\)：PWM 占空比；
- \(V_{\rm BUS}\)：母线电压；
- \(V_{AB}\)：线圈两端平均电压。

---

## 2.2 线圈电流方程

v0 采用等效 RL 模型：

\[
L_{\rm eq}\frac{dI}{dt}+R_{\rm eq}I=V_{AB}
\]

稳态近似：

\[
I_{\rm ss}\approx\frac{V_{AB}}{R_{\rm eq}}
\]

电流纹波近似：

\[
\Delta I\approx
\frac{V_{\rm BUS}}{L_{\rm eq}f_{\rm PWM}}D(1-D)
\]

其中：

- \(f_{\rm PWM}\)：PWM 频率；
- \(R_{\rm eq}\)：线圈直流电阻 + 走线电阻；
- \(L_{\rm eq}\)：实测等效电感。

这些量必须在 bench 上测量，不能填默认值。

---

## 2.3 电流采样

低边采样：

\[
V_{\rm sense}=I\,R_{\rm sense}
\]

电流采样放大器：

\[
V_{\rm ADC}=G_{\rm CSA}V_{\rm sense}
\]

软件读出：

\[
I_{\rm meas}=\frac{V_{\rm ADC}}{G_{\rm CSA}R_{\rm sense}}
\]

硬件过流比较器直接关断：

\[
I_{\rm meas}>I_{\rm limit}
\Rightarrow
\text{Gate Disable}
\]

该比较器不经过 MCU。

---

## 2.4 温度模型

铜损：

\[
P_{\rm Cu}=I_{\rm rms}^2R_{\rm Cu}(T)
\]

铜电阻随温度：

\[
R_{\rm Cu}(T)=R_0[1+\alpha(T-T_0)]
\]

简化热模型：

\[
C_{\rm th}\frac{dT}{dt}
=
P_{\rm Cu}
-
\frac{T-T_{\rm amb}}{R_{\rm th}}
\]

软件只做两件事：

1. 温度过高时降 \(I^\ast\)；
2. 超过硬门限时关断。

---

# 3. 控制板接口

## 3.1 输入

| 信号 | 来源 | 用途 |
|---|---|---|
| \(V_{\rm BUS}\) | 母线采样 | 过压/欠压判断 |
| \(I_{\rm meas}\) | 电流采样 | 电流闭环 |
| \(T_{\rm coil}\) | NTC | 热保护 |
| \(T_{\rm FET}\) | NTC/二极管 | 功率级保护 |
| IMU | 加速度/姿态 | 残余加速度读出 |
| Freq in | 外部频率计 | \(R_{ci}\) 诊断 |
| E-stop | 硬件开关 | 强制关断 |

---

## 3.2 输出

| 信号 | 去向 | 用途 |
|---|---|---|
| PWM_A / PWM_A' | Gate Driver A | 半桥 A |
| PWM_B / PWM_B' | Gate Driver B | 半桥 B |
| Gate Enable | Gate Driver | 总使能 |
| Status LED/UART | 外部调试 | 状态输出 |
| Fault Out | 外部系统 | 故障上报 |

---

# 4. 控制律

## 4.1 电流环

目标电流：

\[
I^\ast=f(\eta)
\]

其中 \(\eta\) 是抹平进度输入；v0 中必须先实验标定 \(f\)。

误差：

\[
e_I=I^\ast-I_{\rm meas}
\]

PI 控制：

\[
u=u_{\rm ff}+K_p e_I+K_i\int e_I\,dt
\]

占空比：

\[
D=\operatorname{clamp}(u,0,1)
\]

PWM 输出：

\[
(D,1-D)
\]

v0 不要求姿态控制，只要求电流闭环稳定。

---

## 4.2 抹平关系

仓库已有：

\[
Q_A(\operatorname{flatten}(u,\eta))
=
(1-\eta)^2Q_A(u)
\]

所以：

\[
\eta\to1
\Rightarrow
Q_A\to0
\]

但 v0 不知道 \(\eta=f(I,f,\text{geometry})\) 的具体函数。  
因此 v0 的任务之一就是标定这个映射。

---

## 4.3 \(R_{ci}\) 诊断接口

仓库判决量：

\[
R_{ci}
=
\frac{1}{1-\mu}-1
\]

反解：

\[
\mu=\frac{R_{ci}}{1+R_{ci}}
\]

判决：

\[
R_{ci}>3\sigma
\Rightarrow
\text{H1 有签名，进入标定}
\]

\[
R_{ci}\approx0
\Rightarrow
\text{按 roadmap 停装置线}
\]

v0 不内置离子阱；只提供频率计接口和外部 bench 触发同步。

---

# 5. 元件选择约束

| 元件 | 约束 |
|---|---|
| MOSFET | 电压裕量足够，低 \(R_{\rm ds(on)}\)，栅极电荷可接受 |
| Gate Driver | 支持母线电压，提供足够峰值栅极电流 |
| Rsense | 功耗 \(I^2R\) 可接受，温漂低 |
| CSA | 带宽覆盖电流环，输入失调可接受 |
| TVS | 钳位电压高于正常工作电压、低于后级耐受 |
| Cbulk | 纹波电流能力足够，低 ESR |
| MCU | ADC 分辨率足够，PWM 死区可配置 |
| NTC | 贴在线圈热点与 MOSFET 热点 |
| 比较器 | 过流关断不经 MCU |
| 连接器 | 功率、采样、调试分区明确 |

v0 不写具体料号、电流、匝数、线径和频率，避免把未标定参数写成结论。

---

# 6. PCB 布局原则

```text
[功率区]  VIN → FUSE/TVS → Cbulk → H桥 → 线圈端子
[采样区]  Rsense → CSA → ADC
[控制区]  MCU / PWM / UART / Status
[安全区]  Comparator → Gate Disable / E-stop
```

原则：

1. 功率回路面积最小；
2. Rsense 使用 Kelvin 采样；
3. 模拟地与数字地单点连接；
4. PWM 走线远离电流采样；
5. MOSFET 与线圈端子附近加强散热铜；
6. Gate Driver 靠近 MOSFET；
7. 故障关断路径不经过软件；
8. bench 与外部离子阱共地方式可切换并记录。

---

# 7. v0 验收流程

| 步骤 | 内容 | 通过条件 |
|---|---|---|
| V0.0 | 目视/连续性/绝缘检查 | 无短路、无反接 |
| V0.1 | 空载 PWM | 栅极波形正确，有死区 |
| V0.2 | 假负载电流环 | \(I_{\rm meas}\) 跟踪 \(I^\ast\) |
| V0.3 | 线圈 RL 标定 | 得到 \(L_{\rm eq},R_{\rm eq}\) |
| V0.4 | 反绕验证 | \(\Gamma_1+\Gamma_2\approx0\) 的结构条件成立 |
| V0.5 | 热标定 | 得到 \(R_{\rm th},C_{\rm th}\) 的有效估计 |
| V0.6 | 外部 \(R_{ci}\) bench | \(R_{ci}>3\sigma\) 或有明确负结果 |
| V0.7 | 故障测试 | 过流/过温/E-stop 均可硬关断 |

V0.6 负结果按 roadmap 处置：若 \(R_{ci}\approx0\) 且精度达标，停装置线。

---

# 8. v0 边界

v0 不证明：

- 能悬浮；
- 能载人；
- 能推进；
- 能转弯；
- 能安全落地；
- \(\mu\) 已被主动产生；
- PMNS / CP / 弱手征。

v0 只证明：

\[
\boxed{
\text{基础场源与闭环控制板可工作，且具备进入 H1 判决的接口。}
}
\]
