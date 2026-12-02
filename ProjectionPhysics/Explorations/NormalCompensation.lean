-- ProjectionPhysics — NormalCompensation：逐点恒速下的法向补偿函数
--
-- 上一轮判死：严格逐点恒速 + 常量法向 ⇒ Ax²=Ay²，平面劈裂为 0。
-- 本模块把法向分量改成由逐点恒速反解出来的相位函数：
--    B(t)² = c² − (Ax cos ωt)² − (Ay sin ωt)²
-- 证明：
--    · 它逐点补偿平面速度，使总速恒为 c；
--    · 圆形 Ax²=Ay² 时它恒定；
--    · 椭圆 Ax²≠Ay² 时它必变；
--    · 端点补偿差 Bq²−B0²=Ax²−Ay²；
--    · 代入 gap_ratio 分母 B²−Ax²/2 后，分母也随相位补偿。
--
-- 边界：不选择具体 Ax,Ay,c，不拟合 0.03，不推出 PMNS/CP/弱手征/截面。

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

import ProjectionPhysics.Explorations.StrictSpeedBoundary
import ProjectionPhysics.Explorations.AveragedWeightBridge

namespace ProjectionPhysics.NormalCompensation

open ProjectionPhysics
open ProjectionPhysics.StrictSpeedBoundary
open ProjectionPhysics.AveragedWeightBridge
open ProjectionPhysics.CompactFiberSpectrumValidation

/-- 由逐点恒速反解出的法向平方。 -/
noncomputable def normalSqFromSpeed (Ax Ay c ω : ℝ) (t : ℝ) : ℝ :=
  c ^ 2 - (Ax * Real.cos (ω * t)) ^ 2 - (Ay * Real.sin (ω * t)) ^ 2

/-- 逐点恒速补全过程：平面两分量 + 法向补偿 = c²。 -/
theorem pointwise_speed_with_normalSq (Ax Ay c ω : ℝ) (t : ℝ) :
    (Ax * Real.cos (ω * t)) ^ 2 +
      (Ay * Real.sin (ω * t)) ^ 2 +
      normalSqFromSpeed Ax Ay c ω t = c ^ 2 := by
  unfold normalSqFromSpeed
  ring

/-- t=0 处法向平方。 -/
theorem normalSq_zero (Ax Ay c ω : ℝ) :
    normalSqFromSpeed Ax Ay c ω 0 = c ^ 2 - Ax ^ 2 := by
  unfold normalSqFromSpeed
  simp [Real.cos_zero, Real.sin_zero]

/-- 四分之一周期处法向平方。 -/
theorem normalSq_quarter (Ax Ay c ω : ℝ) (hω : ω ≠ 0) :
    normalSqFromSpeed Ax Ay c ω (quarterTime ω) = c ^ 2 - Ay ^ 2 := by
  unfold normalSqFromSpeed
  rw [omega_mul_quarter hω]
  simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- 若平面振幅平方相等，法向补偿平方恒定。 -/
theorem normalSq_const_of_equal_squares (Ax Ay c ω : ℝ)
    (hxy : Ax ^ 2 = Ay ^ 2) (t : ℝ) :
    normalSqFromSpeed Ax Ay c ω t = c ^ 2 - Ax ^ 2 := by
  unfold normalSqFromSpeed
  rw [mul_pow, mul_pow]
  rw [← hxy]
  have htrig := Real.sin_sq_add_cos_sq (ω * t)
  nlinarith

/-- 若平面振幅平方不同，法向补偿平方必随相位变化。 -/
theorem normalSq_not_const_of_unequal_squares (Ax Ay c ω : ℝ) (hω : ω ≠ 0)
    (hxy : Ax ^ 2 ≠ Ay ^ 2) :
    ∃ t u : ℝ, normalSqFromSpeed Ax Ay c ω t ≠
      normalSqFromSpeed Ax Ay c ω u := by
  refine ⟨0, quarterTime ω, ?_⟩
  rw [normalSq_zero, normalSq_quarter Ax Ay c ω hω]
  intro h
  apply hxy
  nlinarith

/-- 法向补偿的端点差。 -/
theorem normalSq_endpoint_compensation (Ax Ay c ω : ℝ) (hω : ω ≠ 0) :
    normalSqFromSpeed Ax Ay c ω (quarterTime ω) -
      normalSqFromSpeed Ax Ay c ω 0 = Ax ^ 2 - Ay ^ 2 := by
  rw [normalSq_quarter Ax Ay c ω hω, normalSq_zero]
  ring

/-- 法向平方非负条件：c² 同时支配两个平面振幅平方。 -/
theorem normalSq_nonneg (Ax Ay c ω t : ℝ)
    (hAx : Ax ^ 2 ≤ c ^ 2) (hAy : Ay ^ 2 ≤ c ^ 2) :
    0 ≤ normalSqFromSpeed Ax Ay c ω t := by
  unfold normalSqFromSpeed
  rw [mul_pow, mul_pow]
  have htrig := Real.sin_sq_add_cos_sq (ω * t)
  have hcos_nonneg : 0 ≤ Real.cos (ω * t) ^ 2 := sq_nonneg _
  have hsin_nonneg : 0 ≤ Real.sin (ω * t) ^ 2 := sq_nonneg _
  nlinarith

/-- gap_ratio 的分母形式：把 B² 替换为法向补偿平方。 -/
noncomputable def compensatedDenominator (Ax Ay c ω : ℝ) (t : ℝ) : ℝ :=
  normalSqFromSpeed Ax Ay c ω t - Ax ^ 2 / 2

theorem compensatedDenominator_endpoint_difference (Ax Ay c ω : ℝ) (hω : ω ≠ 0) :
    compensatedDenominator Ax Ay c ω (quarterTime ω) -
      compensatedDenominator Ax Ay c ω 0 = Ax ^ 2 - Ay ^ 2 := by
  unfold compensatedDenominator
  rw [normalSq_quarter Ax Ay c ω hω, normalSq_zero]
  ring

/-- 圆形极限下的分母读数。 -/
theorem compensatedDenominator_circle (A c ω t : ℝ) :
    compensatedDenominator A A c ω t = c ^ 2 - 3 * A ^ 2 / 2 := by
  unfold compensatedDenominator
  rw [normalSq_const_of_equal_squares A A c ω rfl t]
  ring

end ProjectionPhysics.NormalCompensation
