-- ProjectionPhysics — VelocityTiltBridge：倾角与三方向速度权重的桥
--
-- 倾斜圆模给：
--   wx = cos²φ / 8, wy = 1/8, wz = (6+sin²φ)/8
-- 因此：
--   wx / wy = cos²φ
--   sin²φ = 1 − wx / wy
-- 质量比：
--   Δ21/Δ31 = (wy−wx)/(7wy−2wx)
--
-- 观察量级 ρ=3/100 对应 wx/wy=79/94。
-- 这把倾角重新翻译回已有 SLS1 三方向速度权重，不新增本体。

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

import ProjectionPhysics.Explorations.TiltedMassRatio

namespace ProjectionPhysics.VelocityTiltBridge

open ProjectionPhysics
open ProjectionPhysics.TiltedMassRatio
open ProjectionPhysics.TiltedCircleProjection
open ProjectionPhysics.EllipticRadiusPerturbation
open ProjectionPhysics.CompactFiberSpectrumValidation

/-- 倾斜模生成的权重。 -/
noncomputable def tiltedWeights (T : TiltedCircleMode) : ThreeDirectionWeights :=
  weightsFromSquares
    (ampXsq (ellipticPlaneModeOfTilt T))
    (ampYsq (ellipticPlaneModeOfTilt T)) T.c

theorem tilted_ampXsq_eq (T : TiltedCircleMode) :
    ampXsq (ellipticPlaneModeOfTilt T) = T.c ^ 2 / 4 * Real.cos T.φ ^ 2 := by
  unfold ampXsq
  have href : refOmegaSq (ellipticPlaneModeOfTilt T) =
      T.c ^ 2 / (4 * T.R0 ^ 2) := by
    simpa [ellipticPlaneModeOfTilt] using refOmegaSq_eq (ellipticPlaneModeOfTilt T)
  rw [href]
  simp [ellipticPlaneModeOfTilt, tiltedRx]
  field_simp [T.R0_ne]

theorem tilted_ampYsq_eq (T : TiltedCircleMode) :
    ampYsq (ellipticPlaneModeOfTilt T) = T.c ^ 2 / 4 := by
  unfold ampYsq
  have href : refOmegaSq (ellipticPlaneModeOfTilt T) =
      T.c ^ 2 / (4 * T.R0 ^ 2) := by
    simpa [ellipticPlaneModeOfTilt] using refOmegaSq_eq (ellipticPlaneModeOfTilt T)
  rw [href]
  simp [ellipticPlaneModeOfTilt, tiltedRy]
  field_simp [T.R0_ne]

theorem tiltedWeights_wx (T : TiltedCircleMode) :
    (tiltedWeights T).wx = Real.cos T.φ ^ 2 / 8 := by
  unfold tiltedWeights weightsFromSquares
  rw [tilted_ampXsq_eq]
  have hc2 : T.c ^ 2 ≠ 0 := pow_ne_zero 2 T.c_ne
  field_simp [hc2, T.c_ne]
  ring

theorem tiltedWeights_wy (T : TiltedCircleMode) :
    (tiltedWeights T).wy = 1 / 8 := by
  unfold tiltedWeights weightsFromSquares
  rw [tilted_ampYsq_eq]
  have hc2 : T.c ^ 2 ≠ 0 := pow_ne_zero 2 T.c_ne
  field_simp [hc2, T.c_ne]
  ring

theorem tiltedWeights_wz (T : TiltedCircleMode) :
    (tiltedWeights T).wz = (6 + Real.sin T.φ ^ 2) / 8 := by
  unfold tiltedWeights weightsFromSquares
  rw [tilted_ampXsq_eq, tilted_ampYsq_eq]
  have htrig := Real.sin_sq_add_cos_sq T.φ
  have hc2 : T.c ^ 2 ≠ 0 := pow_ne_zero 2 T.c_ne
  field_simp [hc2, T.c_ne]
  nlinarith

theorem tiltedWeights_sum (T : TiltedCircleMode) :
    (tiltedWeights T).wx + (tiltedWeights T).wy + (tiltedWeights T).wz = 1 := by
  rw [tiltedWeights_wx, tiltedWeights_wy, tiltedWeights_wz]
  have htrig := Real.sin_sq_add_cos_sq T.φ
  nlinarith

theorem weight_ratio_eq_cos_sq (T : TiltedCircleMode) :
    (tiltedWeights T).wx / (tiltedWeights T).wy = Real.cos T.φ ^ 2 := by
  rw [tiltedWeights_wx, tiltedWeights_wy]
  field_simp

theorem sin_sq_eq_one_sub_weight_ratio (T : TiltedCircleMode) :
    Real.sin T.φ ^ 2 = 1 - (tiltedWeights T).wx / (tiltedWeights T).wy := by
  rw [weight_ratio_eq_cos_sq]
  have htrig := Real.sin_sq_add_cos_sq T.φ
  nlinarith

/-- 质量比写成权重形式。 -/
theorem tilted_mass_ratio_weights (T : TiltedCircleMode)
    (l : TwoLevelSpectrum) (hgap : l.lam1 - l.lam0 ≠ 0) :
    (energyY (tiltedWeights T) l - energyX (tiltedWeights T) l) /
      (energyZ (tiltedWeights T) l - energyX (tiltedWeights T) l) =
      ((tiltedWeights T).wy - (tiltedWeights T).wx) /
        (7 * (tiltedWeights T).wy - 2 * (tiltedWeights T).wx) := by
  have h := tilted_mass_ratio T l hgap
  have h' :
      (energyY (tiltedWeights T) l - energyX (tiltedWeights T) l) /
        (energyZ (tiltedWeights T) l - energyX (tiltedWeights T) l) =
        Real.sin T.φ ^ 2 / (5 + 2 * Real.sin T.φ ^ 2) := by
    simpa [tiltedWeights] using h
  rw [h']
  rw [tiltedWeights_wx, tiltedWeights_wy]
  have htrig := Real.sin_sq_add_cos_sq T.φ
  have hcosle := Real.cos_sq_le_one T.φ
  have hden1 : 7 - Real.cos T.φ ^ 2 * 2 ≠ 0 := by nlinarith
  have hden1b : 7 - 2 * Real.cos T.φ ^ 2 ≠ 0 := by nlinarith
  have hden2 : 5 + 2 * Real.sin T.φ ^ 2 ≠ 0 := by positivity
  field_simp [hden1, hden1b, hden2]
  nlinarith

/-- 观察比值给权重比 wx/wy=79/94。 -/
theorem observed_ratio_gives_weight_ratio (T : TiltedCircleMode)
    (l : TwoLevelSpectrum) (hgap : l.lam1 - l.lam0 ≠ 0)
    (hobs :
      (energyY (tiltedWeights T) l - energyX (tiltedWeights T) l) /
        (energyZ (tiltedWeights T) l - energyX (tiltedWeights T) l) = (3 / 100 : ℝ)) :
    (tiltedWeights T).wx / (tiltedWeights T).wy = 79 / 94 := by
  have hs := observed_ratio_gives_sin_sq T l hgap (by
    dsimp [tiltedWeights] at hobs ⊢
    exact hobs)
  rw [sin_sq_eq_one_sub_weight_ratio T] at hs
  norm_num at hs ⊢
  nlinarith

end ProjectionPhysics.VelocityTiltBridge
