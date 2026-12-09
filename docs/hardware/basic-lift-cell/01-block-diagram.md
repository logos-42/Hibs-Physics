# 01 BLU 总框图

## 单个 BLU 的五层结构

```mermaid
flowchart TB
  A[机械承载层\n平台/滑板/壳体安装面] --> B[场源层\n同半径反向双线圈]
  B --> C[驱动层\nH 桥 + PWM + 电流闭环]
  C --> D[控制层\nMCU + 状态机 + 差动控制]
  E[感知层\n电流/电压/温度/IMU/高度] --> D
  F[电源层\n主电 + 控制电 + 降落储能] --> C
  F --> D
  D --> G[安全输出\n降功率/受控降落/硬切断]
```

## BLU 内部信号流

```mermaid
flowchart LR
  IMU[IMU / 加速度] --> CTRL[控制状态机]
  HGT[高度 / 距离] --> CTRL
  CUR[电流 / 电压采样] --> CTRL
  TMP[线圈温度] --> CTRL
  RCI[Bench: R_ci 频率读出] -.标定.-> CTRL

  CTRL --> PWM[PWM / 相位分配]
  PWM --> DRV[Gate Driver]
  DRV --> HB[H 桥]
  HB --> COIL[同半径反向双线圈]
  COIL --> FIELD[局部 Q_A → 0 场区域]
  FIELD --> LOAD[平台 + 人/货 + 装置]
```

## 三种封装形态

```mermaid
flowchart TB
  BLU[BLU 标准单元] --> P[平台\nN × BLU + 承载板]
  BLU --> S[滑板\n2 × 2 BLU + 脚踏板]
  BLU --> H[壳体/座舱\nk × BLU + 外壳 + 安全带]
```

## 坐标与差动方向

```text
        forward
           ↑
   BLU_NW  BLU_NE
        platform
   BLU_SW  BLU_SE
           ↓
        backward

左/右差动 → 横滚 / 转向
前/后差动 → 俯仰 / 加速 / 刹车
四角同相 → 升降 / 悬停
```

## 边界

示意图只定义接口，不给尺寸、匝数、线圈间距、峰值电流或实测升力。  
这些必须由 B0–B7 门标定。
