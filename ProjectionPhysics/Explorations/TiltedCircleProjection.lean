-- ProjectionPhysics — TiltedCircleProjection：同一圆的倾斜投影给出椭圆半径
--
-- 已有线索：螺旋 xy 投影是圆（DoubleSlit.helix_xy_projection_is_circle），
-- Clifford 代数中 σ1/σ2 对称，不能单独给 x/y 半径差异。
-- 最干净几何来源是：同一圆所在平面相对观察平面倾斜角 φ。
-- 取 y 轴不缩短、x 轴为投影方向：
--   Ry = R0, Rx = R0 cos φ
-- 则：
--   Ry² − Rx² = R0² sin² φ
-- 最低半角参考模给 ω²=c²/(4R0²)，故：
--   A_y² − A_x² = c²/4 · sin² φ
--
-- 这不是新本体：倾斜角只是同一个紧致隐纤维平面的取向；
-- 未推出 φ 的具体数值，也不拟合 0.03。

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

import ProjectionPhysics.Explorations.EllipticRadiusPerturbation

namespace ProjectionPhysics.TiltedCircleProjection

open ProjectionPhysics
open ProjectionPhysics.EllipticRadiusPerturbation
open ProjectionPhysics.CompactHiddenFiberMode
open ProjectionPhysics.CompactFiberSpectrumValidation

/-- 倾斜圆模：参考圆半径 R0，空间速度 c，平面倾角 φ。 -/
structure TiltedCircleMode where
  R0 : ℝ
  c : ℝ
  φ : ℝ
  R0_ne : R0 ≠ 0
  c_ne : c ≠ 0

/-- 倾斜投影后的短轴半径。 -/
noncomputable def tiltedRx (T : TiltedCircleMode) : ℝ := T.R0 * Real.cos T.φ

/-- 倾斜投影后的长轴半径。 -/
noncomputable def tiltedRy (T : TiltedCircleMode) : ℝ := T.R0

/-- 倾斜投影的椭圆方程：若 cos φ≠0，投影仍是椭圆。 -/
theorem tilted_projection_equation (T : TiltedCircleMode) (θ : ℝ)
    (hcos : Real.cos T.φ ≠ 0) :
    ((tiltedRx T * Real.cos θ) / (T.R0 * Real.cos T.φ)) ^ 2 +
      ((tiltedRy T * Real.sin θ) / T.R0) ^ 2 = 1 := by
  unfold tiltedRx tiltedRy
  field_simp [hcos, T.R0_ne]
  have htrig := Real.sin_sq_add_cos_sq θ
  nlinarith

/-- 半径平方差来自倾角。 -/
theorem tilted_radius_sq_difference (T : TiltedCircleMode) :
    tiltedRy T ^ 2 - tiltedRx T ^ 2 = T.R0 ^ 2 * Real.sin T.φ ^ 2 := by
  unfold tiltedRx tiltedRy
  have htrig := Real.sin_sq_add_cos_sq T.φ
  nlinarith

/-- 由倾斜圆模生成椭圆平面模。 -/
noncomputable def ellipticPlaneModeOfTilt (T : TiltedCircleMode) : EllipticPlaneMode :=
  { Rx := tiltedRx T
    Ry := tiltedRy T
    R0 := T.R0
    c := T.c
    R0_ne := T.R0_ne
    c_ne := T.c_ne }

/-- 倾斜投影下振幅平方差：ΔA² = (c²/4) sin²φ。 -/
theorem tilted_amp_sq_difference (T : TiltedCircleMode) :
    ampYsq (ellipticPlaneModeOfTilt T) - ampXsq (ellipticPlaneModeOfTilt T) =
      T.c ^ 2 / 4 * Real.sin T.φ ^ 2 := by
  rw [amp_sq_difference]
  have href : refOmegaSq (ellipticPlaneModeOfTilt T) =
      T.c ^ 2 / (4 * T.R0 ^ 2) := by
    simpa [ellipticPlaneModeOfTilt] using refOmegaSq_eq (ellipticPlaneModeOfTilt T)
  rw [href]
  have hrad : (ellipticPlaneModeOfTilt T).Ry ^ 2 -
      (ellipticPlaneModeOfTilt T).Rx ^ 2 = T.R0 ^ 2 * Real.sin T.φ ^ 2 := by
    simpa [ellipticPlaneModeOfTilt, tiltedRx, tiltedRy] using tilted_radius_sq_difference T
  rw [hrad]
  field_simp [T.R0_ne]

/-- 零倾角给圆形基准，无质量劈裂。 -/
theorem zero_tilt_no_radius_difference (T : TiltedCircleMode) (hφ : T.φ = 0) :
    tiltedRy T ^ 2 = tiltedRx T ^ 2 := by
  unfold tiltedRx tiltedRy
  rw [hφ]
  simp

theorem zero_tilt_no_splitting (T : TiltedCircleMode) (hφ : T.φ = 0)
    (l : TwoLevelSpectrum) :
    energyY (weightsFromSquares
      (ampXsq (ellipticPlaneModeOfTilt T))
      (ampYsq (ellipticPlaneModeOfTilt T)) T.c) l =
      energyX (weightsFromSquares
      (ampXsq (ellipticPlaneModeOfTilt T))
      (ampYsq (ellipticPlaneModeOfTilt T)) T.c) l := by
  have hR := zero_tilt_no_radius_difference T hφ
  exact equal_radii_no_splitting (ellipticPlaneModeOfTilt T) hR l

/-- 非零倾角（sin φ≠0）给半径各向异性。 -/
theorem nonzero_tilt_gives_radius_difference (T : TiltedCircleMode)
    (hφ : Real.sin T.φ ≠ 0) :
    tiltedRy T ^ 2 ≠ tiltedRx T ^ 2 := by
  intro h
  have hd : tiltedRy T ^ 2 - tiltedRx T ^ 2 = 0 := sub_eq_zero.mpr h
  rw [tilted_radius_sq_difference] at hd
  have hRpos : T.R0 ^ 2 ≠ 0 := pow_ne_zero 2 T.R0_ne
  have hs2 : Real.sin T.φ ^ 2 = 0 := (mul_eq_zero.mp hd).resolve_left hRpos
  apply hφ
  nlinarith [sq_nonneg (Real.sin T.φ)]

/-- 非零倾角给振幅平方差非零。 -/
theorem nonzero_tilt_gives_amp_difference (T : TiltedCircleMode)
    (hφ : Real.sin T.φ ≠ 0) :
    ampYsq (ellipticPlaneModeOfTilt T) ≠ ampXsq (ellipticPlaneModeOfTilt T) := by
  have hR := nonzero_tilt_gives_radius_difference T hφ
  exact radius_anisotropy_gives_splitting (ellipticPlaneModeOfTilt T) hR

/-- 质量比分子直接由倾角给出。 -/
theorem tilted_gap_ratio_numerator (T : TiltedCircleMode)
    (hden : T.c ^ 2 - ampXsq (ellipticPlaneModeOfTilt T) -
        ampYsq (ellipticPlaneModeOfTilt T) / 2 ≠ 0)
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
      (T.c ^ 2 / 8 * Real.sin T.φ ^ 2) /
        (T.c ^ 2 - ampXsq (ellipticPlaneModeOfTilt T) -
          ampYsq (ellipticPlaneModeOfTilt T) / 2) := by
  have h := elliptic_gap_ratio (ellipticPlaneModeOfTilt T) hden l hgap
  have h' :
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
        refOmegaSq (ellipticPlaneModeOfTilt T) *
          ((ellipticPlaneModeOfTilt T).Ry ^ 2 -
            (ellipticPlaneModeOfTilt T).Rx ^ 2) / 2 /
          (T.c ^ 2 - ampXsq (ellipticPlaneModeOfTilt T) -
            ampYsq (ellipticPlaneModeOfTilt T) / 2) := by
    simpa [ellipticPlaneModeOfTilt] using h
  rw [h']
  have hnum : refOmegaSq (ellipticPlaneModeOfTilt T) *
      ((ellipticPlaneModeOfTilt T).Ry ^ 2 - (ellipticPlaneModeOfTilt T).Rx ^ 2) =
      T.c ^ 2 / 4 * Real.sin T.φ ^ 2 := by
    have hnum0 := tilted_amp_sq_difference T
    rw [amp_sq_difference] at hnum0
    simpa [ellipticPlaneModeOfTilt] using hnum0
  rw [hnum]
  ring

end ProjectionPhysics.TiltedCircleProjection
