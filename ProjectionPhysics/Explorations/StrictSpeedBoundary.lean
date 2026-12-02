-- ProjectionPhysics — StrictSpeedBoundary：逐点恒速判死与法向补偿
--
-- 本模块检验一个关键前提：
--   若严格坚持 SLS1 的“逐点总速恒定”，且平面为 Ax cos/Ay sin、法向为常量 B，
--   则在 t=0 与四分之一周期处比较，立刻得到 Ax²=Ay²。
--   因此严格逐点恒速 + 常量法向 ⇒ 平面劈裂为零。
--
-- 若观测到非零小劈裂，则必须改变其中一项：
--   1. 法向不再是常量 B，而是随相位补偿；
--   2. 或恒速只在平均层成立。
--
-- 本模块只证明结构与边界，不拟合 0.03。

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

import ProjectionPhysics.Explorations.AveragedWeightBridge

namespace ProjectionPhysics.StrictSpeedBoundary

open ProjectionPhysics
open ProjectionPhysics.AveragedWeightBridge
open ProjectionPhysics.CompactFiberSpectrumValidation

/-- 四分之一周期。 -/
noncomputable def quarterTime (ω : ℝ) : ℝ :=
  Real.pi / (2 * ω)

lemma omega_mul_quarter {ω : ℝ} (hω : ω ≠ 0) :
    ω * quarterTime ω = Real.pi / 2 := by
  unfold quarterTime
  field_simp [hω]

/-- 逐点恒速 + 常量法向 ⇒ Ax²=Ay²。 -/
theorem equal_x_y_sq_of_strict_constant_speed
    (Ax Ay B c ω : ℝ) (hω : ω ≠ 0)
    (h0 : (Ax * Real.cos (ω * 0)) ^ 2 +
          (Ay * Real.sin (ω * 0)) ^ 2 + B ^ 2 = c ^ 2)
    (hq : (Ax * Real.cos (ω * quarterTime ω)) ^ 2 +
          (Ay * Real.sin (ω * quarterTime ω)) ^ 2 + B ^ 2 = c ^ 2) :
    Ax ^ 2 = Ay ^ 2 := by
  have h0' : Ax ^ 2 + B ^ 2 = c ^ 2 := by
    simpa [Real.cos_zero, Real.sin_zero] using h0
  have hq' : Ay ^ 2 + B ^ 2 = c ^ 2 := by
    rw [omega_mul_quarter hω] at hq
    simpa [Real.cos_pi_div_two, Real.sin_pi_div_two] using hq
  nlinarith

/-- 严格逐点恒速 + 常量法向 ⇒ 平均质量比平面劈裂为 0。 -/
theorem strict_constant_speed_zero_plane_ratio
    (Ax Ay B c2 ω : ℝ) (hω : ω ≠ 0) (hc2ne : c2 ≠ 0)
    (hden : B ^ 2 - Ax ^ 2 / 2 ≠ 0)
    (l : TwoLevelSpectrum) (hgap : l.lam1 - l.lam0 ≠ 0)
    (hxy : Ax ^ 2 = Ay ^ 2) :
    (energyY (averagedWeights Ax Ay B c2 ω) l -
        energyX (averagedWeights Ax Ay B c2 ω) l) /
      (energyZ (averagedWeights Ax Ay B c2 ω) l -
        energyX (averagedWeights Ax Ay B c2 ω) l) = 0 := by
  have h := averaged_gap_ratio Ax Ay B c2 ω hω hc2ne hden l hgap
  rw [h]
  have hzero : Ay ^ 2 - Ax ^ 2 = 0 := by linarith
  rw [hzero]
  norm_num

/-- 法向补偿关系：若逐点恒速但法向在四分之一周期取另一个值，
--    平面椭圆度必须由法向平方差补偿。 -/
theorem normal_square_compensation
    (Ax Ay B0 Bq c : ℝ)
    (h0 : Ax ^ 2 + B0 ^ 2 = c ^ 2)
    (hq : Ay ^ 2 + Bq ^ 2 = c ^ 2) :
    Bq ^ 2 - B0 ^ 2 = Ax ^ 2 - Ay ^ 2 := by
  nlinarith

/-- 若平面椭圆度非零，则法向平方必须变化。 -/
theorem ellipticity_forces_normal_variation
    (Ax Ay B0 Bq c : ℝ)
    (h0 : Ax ^ 2 + B0 ^ 2 = c ^ 2)
    (hq : Ay ^ 2 + Bq ^ 2 = c ^ 2)
    (hell : Ax ^ 2 ≠ Ay ^ 2) :
    Bq ^ 2 ≠ B0 ^ 2 := by
  intro hB
  have hcomp := normal_square_compensation Ax Ay B0 Bq c h0 hq
  apply hell
  nlinarith

/-- 判死账本：严格恒速 + 常量法向不能给非零平面劈裂。 -/
def StrictConstantSpeedGivesSplitting : Prop := False

theorem strict_constant_speed_not_give_splitting :
    ¬ StrictConstantSpeedGivesSplitting := by
  intro h
  exact h

end ProjectionPhysics.StrictSpeedBoundary
