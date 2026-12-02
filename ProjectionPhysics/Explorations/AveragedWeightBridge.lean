-- ProjectionPhysics — AveragedWeightBridge：周期平均权重接到质量比
--
-- 把 PlanarVelocityAverage 的均方读出接到 CompactFiberSpectrumValidation 的 gap_ratio：
--   v_x(t)=Ax cos(ωt), v_y(t)=Ay sin(ωt), v_z(t)=B
-- 一周期权重：
--   wx = (Ax²/2)/c2, wy = (Ay²/2)/c2, wz = B²/c2
-- 因而：
--   (E_y−E_x)/(E_z−E_x) = ((Ay²−Ax²)/2)/(B²−Ax²/2)
-- 圆形平面运动 Ax=Ay 给零劈裂；椭圆修正给小劈裂。
--
-- 边界：本模块不选择 Ax,Ay,B，不拟合 0.03，不推出味/CP/弱手征。

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

import ProjectionPhysics.Explorations.PlanarVelocityAverage
import ProjectionPhysics.Explorations.CompactFiberSpectrumValidation

namespace ProjectionPhysics.AveragedWeightBridge

open ProjectionPhysics
open ProjectionPhysics.PlanarVelocityAverage
open ProjectionPhysics.CompactFiberSpectrumValidation

/-- 椭圆平面运动 + 常量法向的平均权重。 -/
noncomputable def averagedWeights (Ax Ay B c2 ω : ℝ) : ThreeDirectionWeights :=
  { wx := meanSquareWeight (fun t : ℝ => Ax * Real.cos (ω * t)) (2 * Real.pi / ω) c2
    wy := meanSquareWeight (fun t : ℝ => Ay * Real.sin (ω * t)) (2 * Real.pi / ω) c2
    wz := meanSquareWeight (fun _ : ℝ => B) (2 * Real.pi / ω) c2 }

theorem averaged_wx (Ax Ay B c2 ω : ℝ) (hω : ω ≠ 0) :
    (averagedWeights Ax Ay B c2 ω).wx = (Ax ^ 2 / 2) / c2 := by
  unfold averagedWeights meanSquareWeight
  rw [meanSquare_cos Ax ω hω]

theorem averaged_wy (Ax Ay B c2 ω : ℝ) (hω : ω ≠ 0) :
    (averagedWeights Ax Ay B c2 ω).wy = (Ay ^ 2 / 2) / c2 := by
  unfold averagedWeights meanSquareWeight
  rw [meanSquare_sin Ay ω hω]

theorem averaged_wz (Ax Ay B c2 ω : ℝ) (hω : ω ≠ 0) :
    (averagedWeights Ax Ay B c2 ω).wz = B ^ 2 / c2 := by
  unfold averagedWeights meanSquareWeight
  rw [meanSquare_const B (2 * Real.pi / ω) (period_ne_zero hω)]

/-- 若 c2 正好是一周期总均方，则权重和为 1。 -/
theorem averagedWeights_sum_eq_one (Ax Ay B c2 ω : ℝ) (hω : ω ≠ 0)
    (hc2 : c2 = Ax ^ 2 / 2 + Ay ^ 2 / 2 + B ^ 2) (hc2ne : c2 ≠ 0) :
    (averagedWeights Ax Ay B c2 ω).wx +
      (averagedWeights Ax Ay B c2 ω).wy +
      (averagedWeights Ax Ay B c2 ω).wz = 1 := by
  rw [averaged_wx Ax Ay B c2 ω hω,
      averaged_wy Ax Ay B c2 ω hω,
      averaged_wz Ax Ay B c2 ω hω]
  field_simp [hc2ne]
  rw [hc2]
  ring_nf

/-- 圆形平面运动 Ax=Ay 给平面权重相等。 -/
theorem circular_averaged_plane_weights_equal (A B c2 ω : ℝ) (hω : ω ≠ 0) :
    (averagedWeights A A B c2 ω).wx = (averagedWeights A A B c2 ω).wy := by
  rw [averaged_wx A A B c2 ω hω, averaged_wy A A B c2 ω hω]

/-- 椭圆平均质量比公式。 -/
theorem averaged_gap_ratio (Ax Ay B c2 ω : ℝ) (hω : ω ≠ 0)
    (hc2ne : c2 ≠ 0) (hden : B ^ 2 - Ax ^ 2 / 2 ≠ 0)
    (l : TwoLevelSpectrum) (hgap : l.lam1 - l.lam0 ≠ 0) :
    (energyY (averagedWeights Ax Ay B c2 ω) l -
        energyX (averagedWeights Ax Ay B c2 ω) l) /
      (energyZ (averagedWeights Ax Ay B c2 ω) l -
        energyX (averagedWeights Ax Ay B c2 ω) l) =
      ((Ay ^ 2 - Ax ^ 2) / 2) / (B ^ 2 - Ax ^ 2 / 2) := by
  have hwden : (averagedWeights Ax Ay B c2 ω).wz -
      (averagedWeights Ax Ay B c2 ω).wx ≠ 0 := by
    rw [averaged_wz Ax Ay B c2 ω hω, averaged_wx Ax Ay B c2 ω hω]
    have hrewrite : B ^ 2 / c2 - (Ax ^ 2 / 2) / c2 =
        (B ^ 2 - Ax ^ 2 / 2) / c2 := by
      ring_nf
    rw [hrewrite]
    exact div_ne_zero hden hc2ne
  have h := gap_ratio (averagedWeights Ax Ay B c2 ω) l hwden hgap
  rw [h]
  rw [averaged_wy Ax Ay B c2 ω hω,
      averaged_wx Ax Ay B c2 ω hω,
      averaged_wz Ax Ay B c2 ω hω]
  field_simp [hc2ne, hden]

/-- 圆形极限给零平面劈裂。 -/
theorem circular_averaged_gap_ratio_zero (A B c2 ω : ℝ) (hω : ω ≠ 0)
    (hc2ne : c2 ≠ 0) (hden : B ^ 2 - A ^ 2 / 2 ≠ 0)
    (l : TwoLevelSpectrum) (hgap : l.lam1 - l.lam0 ≠ 0) :
    (energyY (averagedWeights A A B c2 ω) l -
        energyX (averagedWeights A A B c2 ω) l) /
      (energyZ (averagedWeights A A B c2 ω) l -
        energyX (averagedWeights A A B c2 ω) l) = 0 := by
  rw [averaged_gap_ratio A A B c2 ω hω hc2ne hden l hgap]
  ring

/-- 法向均方不同 → 法向能量与平面 X 能量分叉。 -/
theorem averaged_normal_splits (Ax Ay B c2 ω : ℝ) (hω : ω ≠ 0)
    (hc2ne : c2 ≠ 0) (hden : B ^ 2 - Ax ^ 2 / 2 ≠ 0)
    (l : TwoLevelSpectrum) (hgap : l.lam1 - l.lam0 ≠ 0) :
    energyZ (averagedWeights Ax Ay B c2 ω) l ≠
      energyX (averagedWeights Ax Ay B c2 ω) l := by
  have hwden : (averagedWeights Ax Ay B c2 ω).wz -
      (averagedWeights Ax Ay B c2 ω).wx ≠ 0 := by
    rw [averaged_wz Ax Ay B c2 ω hω, averaged_wx Ax Ay B c2 ω hω]
    have hrewrite : B ^ 2 / c2 - (Ax ^ 2 / 2) / c2 =
        (B ^ 2 - Ax ^ 2 / 2) / c2 := by
      ring_nf
    rw [hrewrite]
    exact div_ne_zero hden hc2ne
  have hdiff : energyZ (averagedWeights Ax Ay B c2 ω) l -
      energyX (averagedWeights Ax Ay B c2 ω) l =
      ((averagedWeights Ax Ay B c2 ω).wz -
        (averagedWeights Ax Ay B c2 ω).wx) * (l.lam1 - l.lam0) := by
    unfold energyX energyZ
    ring
  intro heq
  have hz : energyZ (averagedWeights Ax Ay B c2 ω) l -
      energyX (averagedWeights Ax Ay B c2 ω) l = 0 := sub_eq_zero.mpr heq
  rw [hdiff] at hz
  exact (mul_ne_zero hwden hgap) hz

/-- 边界：具体 0.03 仍未被推出。 -/
def ExactMassRatioFromAverageWeights : Prop := False

theorem exact_mass_ratio_not_from_average_weights :
    ¬ ExactMassRatioFromAverageWeights := by
  intro h
  exact h

end ProjectionPhysics.AveragedWeightBridge
