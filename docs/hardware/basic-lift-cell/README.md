# 基础升力单元 BLU 硬件文档

本文件夹存放“人载平台 / 滑板 / 壳体”共用的基础升力单元 BLU 的硬件设计文档。

## 文件

- `01-block-diagram.md`：BLU 总框图与三种封装形态；
- `02-circuit-topology.md`：基础电路原理图与电流回路；
- `03-component-list.md`：基础电路元件清单；
- `04-safety-state-machine.md`：失效安全状态机；
- `05-array-layout.md`：平台 / 滑板 / 壳体的阵列布局示意；
- `06-control-autonomy-optimization.md`：是否需要芯片、自主性分级、BLU 优化方向与工程版本；
- `07-prototype-v0.md`：原型 v0 的 bench 定位、反绕线圈等效电路、H 桥公式、电流/温度/\(R_{ci}\) 接口与验收流程；
- `08-field-coverage-support-redesign.md`：承载逻辑重构——从底部托举改为场覆盖体积包裹，修正旧 \(F_{\rm cell}\) 机械类比。

## 纪律

1. 反引力场源只负责局部 \(Q_A\to0\)，不是负重力；
2. \(\mu\to1\) 是随流/自由落体，不等于悬浮；
3. 只写拓扑与接口，不填未标定的尺寸、匝数、电流、功率、成本；
4. 已知实验口径只包括仓库已有的 5–12 V H 桥 + MCU/PWM + 电流/频率/加速度读出；
5. 载人前必须通过 bench、系留、配重、失效落地门。

## 一句话

\[
\boxed{
\text{BLU}=
\text{同半径反向双线圈}
+
\text{H 桥/PWM}
+
\text{传感闭环}
+
\text{安全状态机}
}
\]
