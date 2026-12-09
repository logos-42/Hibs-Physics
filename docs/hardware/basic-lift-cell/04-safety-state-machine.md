# 04 失效安全状态机

## 状态

```mermaid
stateDiagram-v2
  [*] --> OFF
  OFF --> SELFTEST: 上电
  SELFTEST --> BENCH: bench 通过
  SELFTEST --> FAULT: 自检失败
  BENCH --> STANDBY: 电压/电流/温度正常
  STANDBY --> HOVER: 请求悬浮
  HOVER --> TRANSLATE: 姿态稳定
  TRANSLATE --> HOVER: 停止平移
  HOVER --> DESCEND: 请求降落
  TRANSLATE --> DESCEND: 请求降落
  DESCEND --> LANDING: 接近地面
  LANDING --> OFF: 触地并锁定

  HOVER --> FAILSAFE: 主电/姿态/温度异常
  TRANSLATE --> FAILSAFE: 主电/姿态/温度异常
  FAILSAFE --> DESCEND: 降落储能可用
  FAILSAFE --> HARD_CUTOFF: 储能不可用
  HARD_CUTOFF --> [*]
```

## 失效触发

| 失效 | 触发 | 动作 |
|---|---|---|
| 主电掉电 | 母线电压低于门限 | 切降落储能 |
| 控制电源失效 | 逻辑电源异常 | 独立安全 MCU 接管 |
| 线圈过流 | COMP 直接触发 | 硬件关断该 BLU |
| 线圈过热 | NTC 超门限 | 降功率，必要时降落 |
| IMU 分歧 | 主/备姿态不一致 | 进入 FAILSAFE |
| 高度异常 | 高度传感器失效 | 降速并降落 |
| 姿态失控 | 姿态角/角速度越界 | FAILSAFE |
| 通信失联 | 上位机超时 | 保持最近安全状态或降落 |

## 降落原则

1. 不使用“场突然全关”；
2. 先切非关键负载；
3. 保持最小姿态控制；
4. 使用剩余场源降低加速度；
5. 机械起落架/气囊吸收触地能量；
6. 触地后硬件锁定。

\[
\boxed{
\text{反引力系统不能是唯一生命保障系统}
}
\]

## 载人前门

| 门 | 内容 |
|---|---|
| B0 | 单 BLU bench |
| B1 | 静态悬浮 |
| B2 | 配重系留 |
| B3 | 姿态控制 |
| B4 | 平移控制 |
| B5 | 主电断开受控降落 |
| B6 | 载人系留 |
| B7 | 低高度自由飞 |

未过 B5 不载人。
