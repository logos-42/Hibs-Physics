-- ProjectionPhysics — TiltedMassRatio：质量比化为单一倾角公式
--
-- 由 TiltedCircleProjection 已知：
--   Rx=R0 cosφ, Ry=R0, ω²=c²/(4R0²)
-- 代入有效质量比后化简：
--   Δ21/Δ31 = sin²φ / (5 + 2 sin²φ)
--
-- 反解公式：若测得比值 ρ，则
--   sin²φ = 5ρ / (1 − 2ρ)
-- 观察量级 ρ=3/100 对应 sin²φ=15/94。
--
-- 这只是结构性约束，不是声称已由第一原理推出 φ=arcsin sqrt(15/94)。

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

import ProjectionPhysics.Explorations.TiltedCircleProjection

namespace ProjectionPhysics.TiltedMassRatio

open ProjectionPhysics
open ProjectionPhysics.TiltedCircleProjection
open ProjectionPhysics.EllipticRadiusPerturbation
open ProjectionPhysics.CompactFiberSpectrumValidation

/-- 倾斜圆模的有效分母。 -/
theorem tilted_denominator_eq (T : TiltedCircleMode) :
    T.c ^ 2 - ampXsq (ellipticPlaneModeOfTilt T) -
        ampYsq (ellipticPlaneModeOfTilt T) / 2 =
      T.c ^ 2 * (5 + 2 * Real.sin T.φ ^ 2) / 8 := by
  unfold ampXsq ampYsq
  have href : refOmegaSq (ellipticPlaneModeOfTilt T) =
      T.c ^ 2 / (4 * T.R0 ^ 2) := by
    simpa [ellipticPlaneModeOfTilt] using refOmegaSq_eq (ellipticPlaneModeOfTilt T)
  rw [href]
  simp [ellipticPlaneModeOfTilt, tiltedRx, tiltedRy]
  field_simp [T.R0_ne]
  have htrig := Real.sin_sq_add_cos_sq T.φ
  nlinarith

/-- 倾斜圆模分母非零。 -/
theorem tilted_denominator_ne_zero (T : TiltedCircleMode) :
    T.c ^ 2 - ampXsq (ellipticPlaneModeOfTilt T) -
        ampYsq (ellipticPlaneModeOfTilt T) / 2 ≠ 0 := by
  rw [tilted_denominator_eq]
  have hcpos : 0 < T.c ^ 2 := sq_pos_of_ne_zero T.c_ne
  have hfacpos : 0 < 5 + 2 * Real.sin T.φ ^ 2 := by positivity
  positivity

/-- 倾斜圆模质量比只依赖 sin²φ。 -/
theorem tilted_mass_ratio (T : TiltedCircleMode)
    (l : TwoLevelSpectrum) (hgap : l.lam1 - l.lam0 ≠ 0) :
    (energyY (weightsFromSquares
        (ampXsq (ellipticPlaneModeOfTilt T))
        (ampYsq (ellipticPlaneModeOfTilt T)) T.c) l -
        energyX (weightsFromSquares
        (ampXsq (ellipticPlaneModeOfTilt T))
        (ampYsq (ellipticPlaneModeOfTilt T)) T.c) l) /
      (energyZ (weightsFromSquares
        (ampXsq (ellipticPlaneModeOfTilt T))
        (ampYsq (ellipticPlaneModeOfTilt T)) T.c) l -
        energyX (weightsFromSquares
        (ampXsq (ellipticPlaneModeOfTilt T))
        (ampYsq (ellipticPlaneModeOfTilt T)) T.c) l) =
      Real.sin T.φ ^ 2 / (5 + 2 * Real.sin T.φ ^ 2) := by
  have h := tilted_gap_ratio_numerator T (tilted_denominator_ne_zero T) l hgap
  rw [h, tilted_denominator_eq]
  have hc2 : T.c ^ 2 ≠ 0 := pow_ne_zero 2 T.c_ne
  field_simp [hc2, T.c_ne]

/-- 反解：由比值 ρ 求 sin²φ。 -/
theorem solve_tilt_from_ratio {s ρ : ℝ}
    (hden : 5 + 2 * s ≠ 0)
    (hr : s / (5 + 2 * s) = ρ)
    (hρ : 1 - 2 * ρ ≠ 0) :
    s = 5 * ρ / (1 - 2 * ρ) := by
  have hden' : 5 + s * 2 ≠ 0 := by
    intro h
    apply hden
    nlinarith
  have hρ' : 1 - ρ * 2 ≠ 0 := by
    intro h
    apply hρ
    nlinarith
  field_simp [hden'] at hr
  field_simp [hρ']
  nlinarith

/-- 观察量级 0.03 给 sin²φ=15/94。 -/
theorem observed_ratio_gives_sin_sq (T : TiltedCircleMode)
    (l : TwoLevelSpectrum) (hgap : l.lam1 - l.lam0 ≠ 0)
    (hobs :
      (energyY (weightsFromSquares
          (ampXsq (ellipticPlaneModeOfTilt T))
          (ampYsq (ellipticPlaneModeOfTilt T)) T.c) l -
          energyX (weightsFromSquares
          (ampXsq (ellipticPlaneModeOfTilt T))
          (ampYsq (ellipticPlaneModeOfTilt T)) T.c) l) /
        (energyZ (weightsFromSquares
          (ampXsq (ellipticPlaneModeOfTilt T))
          (ampYsq (ellipticPlaneModeOfTilt T)) T.c) l -
          energyX (weightsFromSquares
          (ampXsq (ellipticPlaneModeOfTilt T))
          (ampYsq (ellipticPlaneModeOfTilt T)) T.c) l) = (3 / 100 : ℝ)) :
    Real.sin T.φ ^ 2 = 15 / 94 := by
  have h := tilted_mass_ratio T l hgap
  rw [hobs] at h
  have hden : 5 + 2 * Real.sin T.φ ^ 2 ≠ 0 := by positivity
  have hρ : 1 - 2 * (3 / 100 : ℝ) ≠ 0 := by norm_num
  have hs := solve_tilt_from_ratio hden h.symm hρ
  norm_num at hs ⊢
  exact hs

/-- 边界：观察比值没有推出具体 φ。 -/
def TiltAngleDerivedFromObservation : Prop := False

theorem tilt_angle_not_derived_from_observation :
    ¬ TiltAngleDerivedFromObservation := by
  intro h
  exact h

end ProjectionPhysics.TiltedMassRatio
