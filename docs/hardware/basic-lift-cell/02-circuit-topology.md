# 02 基础电路原理图

## 1. bench v0：单 H 桥驱动串联反绕双线圈

```text
                 +VBUS
                   │
                FUSE/TVS
                   │
                 Cbulk
                   │
        ┌──────────┴──────────┐
        │                     │
      Q1                     Q2
   PWM_A               PWM_B
        │                     │
        ├──── OUT_A ── L1 ── ● ── L2 ── OUT_B ────┤
        │                  ↻      ↺               │
      Q3                     Q4
   PWM_A'              PWM_B'
        │                     │
        └──────────┬──────────┘
                   │
              Rsense / Hall
                   │
                  GND
```

约定：

- \(L_1,L_2\) 同半径；
- 绕向相反；
- 串联电流相同；
- 由于绕向相反，环流满足：
  \[
  \Gamma_1+\Gamma_2=0
  \]
- 目标：
  \[
  Q_A(C_1+C_2)\to0
  \]

## 2. 载人 v1：双 H 桥独立驱动

```text
        +VBUS
          │
      FUSE/TVS + Cbulk
          │
   ┌──────┴──────┐
   │             │
 H-bridge A   H-bridge B
   │             │
  L1↻           L2↺
   │             │
 I_sense A     I_sense B
   │             │
  GND           GND
```

要求：

\[
I_1 \approx -I_2
\]

由控制器闭环保持。  
双 H 桥允许单线圈故障时隔离，适合载人版本。

## 3. 控制与采样链路

```text
MCU/PWM ──> Gate Driver ──> Q1..Q4
   │
   ├── ADC <── Current Sense Amplifier <── Rsense/Hall
   ├── ADC <── NTC / 线圈温度
   ├── ADC <── VBUS 电压
   ├── SPI/I2C <── IMU
   ├── ADC/Timer <── 高度/距离传感器
   └── Watchdog ──> Gate Disable / Hardware Cutoff
```

## 4. 电源分层

```text
主电池/外部电源
   │
   ├── FUSE / TVS / 反接保护
   ├── Cbulk
   ├── DC-DC -> 线圈驱动电源
   ├── LDO/DC-DC -> MCU + 传感器电源
   ├── 独立控制电源 -> MCU/IMU 最小系统
   └── 降落储能 -> 降落模式专用供电
```

## 5. 保护

必须有：

- 输入保险；
- TVS 过压钳位；
- 母线电压采样；
- 过流比较器直接关断；
- 线圈温度采样；
- MOSFET 温度采样；
- PWM 死区；
- Watchdog 关断；
- 调试/维护物理断电开关。

## 6. 已知与未知

已知实验口径：

- 5–12 V H 桥；
- MCU/PWM；
- 电流/频率/加速度读出。

未知，必须标定：

- 线圈半径；
- 匝数；
- 线材截面；
- 峰值电流；
- 线圈间距；
- RMF 频率；
- 单 BLU 有效升力；
- 单 BLU 功耗；
- 载人安全系数。
