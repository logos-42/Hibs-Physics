-- ProjectionPhysics — EllipticRadiusPerturbation：椭圆扰动的半径来源
--
-- 最低半角模给圆形基准 A²=c²/4。若同一隐相位频率下平面两方向半径不同，
-- 则 A_x²=ω²Rx²、A_y²=ω²Ry²，故：
--   A_y²−A_x² = ω²(Ry²−Rx²)
-- 最低半角参考模 ω²=c²/(4R0²) 给：
--   A_y²−A_x² = c²/(4R0²) · (Ry²−Rx²)
--
-- 这把质量比分子从自由振幅差推进为隐纤维半径各向异性。
-- 仍未推出为什么 Rx,Ry 有某个具体比值，也不拟合 0.03。

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

import ProjectionPhysics.Explorations.CompactPlaneAmplitude
import ProjectionPhysics.Explorations.NormalCompensationAverage
import ProjectionPhysics.Explorations.CompactFiberSpectrumValidation

namespace ProjectionPhysics.EllipticRadiusPerturbation

open ProjectionPhysics
open ProjectionPhysics.CompactHiddenFiberMode
open ProjectionPhysics.CompactFiberSpectrumValidation
open ProjectionPhysics.NormalCompensationAverage
open ProjectionPhysics.CompactFiberSpectrumValidation
open ProjectionPhysics.CompactFiberSpectrumValidation

/-- 椭圆平面模：共同参考半径 R0 给相位频率，Rx/Ry 给两个平面振幅半径。 -/
structure EllipticPlaneMode where
  Rx : ℝ
  Ry : ℝ
  R0 : ℝ
  c : ℝ
  R0_ne : R0 ≠ 0
  c_ne : c ≠ 0

/-- 参考紧致半角模的频平方。 -/
noncomputable def refOmegaSq (E : EllipticPlaneMode) : ℝ :=
  omegaSq E.R0 E.c 1

theorem refOmegaSq_eq (E : EllipticPlaneMode) :
    refOmegaSq E = E.c ^ 2 / (4 * E.R0 ^ 2) := by
  unfold refOmegaSq omegaSq
  have hw : modeWavenumber E.R0 (1 : ℤ) = (1 / 2) / E.R0 := by
    simpa using wavenumber_half_integer E.R0 E.R0_ne 0
  rw [hw]
  field_simp [E.R0_ne]
  ring

theorem refOmegaSq_pos (E : EllipticPlaneMode) : 0 < refOmegaSq E := by
  rw [refOmegaSq_eq]
  have hcpos : 0 < E.c ^ 2 := sq_pos_of_ne_zero E.c_ne
  have hRpos : 0 < E.R0 ^ 2 := sq_pos_of_ne_zero E.R0_ne
  positivity

/-- 两方向振幅平方由共同频平方 × 半径平方给出。 -/
noncomputable def ampXsq (E : EllipticPlaneMode) : ℝ := refOmegaSq E * E.Rx ^ 2
noncomputable def ampYsq (E : EllipticPlaneMode) : ℝ := refOmegaSq E * E.Ry ^ 2

theorem amp_sq_difference (E : EllipticPlaneMode) :
    ampYsq E - ampXsq E = refOmegaSq E * (E.Ry ^ 2 - E.Rx ^ 2) := by
  unfold ampYsq ampXsq
  ring

theorem amp_sq_difference_half (E : EllipticPlaneMode) :
    ampYsq E - ampXsq E =
      (E.c ^ 2 / (4 * E.R0 ^ 2)) * (E.Ry ^ 2 - E.Rx ^ 2) := by
  rw [amp_sq_difference, refOmegaSq_eq]

theorem radius_anisotropy_gives_splitting (E : EllipticPlaneMode)
    (hR : E.Ry ^ 2 ≠ E.Rx ^ 2) :
    ampYsq E ≠ ampXsq E := by
  intro h
  apply hR
  have hdiff : ampYsq E - ampXsq E = 0 := sub_eq_zero.mpr h
  rw [amp_sq_difference] at hdiff
  have hpos := ne_of_gt (refOmegaSq_pos E)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hpos)

/-- 直接以振幅平方写的质量比。 -/
noncomputable def weightsFromSquares (sx sy c : ℝ) : ThreeDirectionWeights :=
  { wx := (sx / 2) / c ^ 2
    wy := (sy / 2) / c ^ 2
    wz := (c ^ 2 - sx / 2 - sy / 2) / c ^ 2 }

theorem weightsFromSquares_sum (sx sy c : ℝ) (hc : c ≠ 0) :
    (weightsFromSquares sx sy c).wx +
      (weightsFromSquares sx sy c).wy +
      (weightsFromSquares sx sy c).wz = 1 := by
  unfold weightsFromSquares
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  field_simp [hc2]
  ring

theorem gap_ratio_from_squares (sx sy c : ℝ) (hc : c ≠ 0)
    (hden : c ^ 2 - sx - sy / 2 ≠ 0)
    (l : TwoLevelSpectrum) (hgap : l.lam1 - l.lam0 ≠ 0) :
    (energyY (weightsFromSquares sx sy c) l -
        energyX (weightsFromSquares sx sy c) l) /
      (energyZ (weightsFromSquares sx sy c) l -
        energyX (weightsFromSquares sx sy c) l) =
      ((sy - sx) / 2) / (c ^ 2 - sx - sy / 2) := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hwden : (weightsFromSquares sx sy c).wz -
      (weightsFromSquares sx sy c).wx ≠ 0 := by
    unfold weightsFromSquares
    have hrewrite :
        (c ^ 2 - sx / 2 - sy / 2) / c ^ 2 - (sx / 2) / c ^ 2 =
          (c ^ 2 - sx - sy / 2) / c ^ 2 := by
      ring_nf
    rw [hrewrite]
    exact div_ne_zero hden hc2
  have h := gap_ratio (weightsFromSquares sx sy c) l hwden hgap
  rw [h]
  unfold weightsFromSquares
  field_simp [hc2, hden]
  ring

/-- 椭圆平面模的质量比：分子来自半径各向异性。 -/
theorem elliptic_gap_ratio (E : EllipticPlaneMode)
    (hden : E.c ^ 2 - ampXsq E - ampYsq E / 2 ≠ 0)
    (l : TwoLevelSpectrum) (hgap : l.lam1 - l.lam0 ≠ 0) :
    (energyY (weightsFromSquares (ampXsq E) (ampYsq E) E.c) l -
        energyX (weightsFromSquares (ampXsq E) (ampYsq E) E.c) l) /
      (energyZ (weightsFromSquares (ampXsq E) (ampYsq E) E.c) l -
        energyX (weightsFromSquares (ampXsq E) (ampYsq E) E.c) l) =
      (refOmegaSq E * (E.Ry ^ 2 - E.Rx ^ 2) / 2) /
        (E.c ^ 2 - ampXsq E - ampYsq E / 2) := by
  have h := gap_ratio_from_squares (ampXsq E) (ampYsq E) E.c E.c_ne hden l hgap
  rw [h]
  rw [amp_sq_difference]

/-- 两半径平方相等则无劈裂。 -/
theorem equal_radii_no_splitting (E : EllipticPlaneMode)
    (hR : E.Ry ^ 2 = E.Rx ^ 2)
    (l : TwoLevelSpectrum) :
    energyY (weightsFromSquares (ampXsq E) (ampYsq E) E.c) l =
      energyX (weightsFromSquares (ampXsq E) (ampYsq E) E.c) l := by
  have hamp : ampYsq E = ampXsq E := by
    unfold ampYsq ampXsq
    rw [hR]
  unfold weightsFromSquares energyX energyY
  rw [hamp]
  ring

/-- 两半径平方不同则产生劈裂，前提是分母与谱劈裂非零。 -/
theorem different_radii_splitting (E : EllipticPlaneMode)
    (hR : E.Ry ^ 2 ≠ E.Rx ^ 2)
    (hden : E.c ^ 2 - ampXsq E - ampYsq E / 2 ≠ 0)
    (l : TwoLevelSpectrum) (hgap : l.lam1 - l.lam0 ≠ 0) :
    energyY (weightsFromSquares (ampXsq E) (ampYsq E) E.c) l ≠
      energyX (weightsFromSquares (ampXsq E) (ampYsq E) E.c) l := by
  let w := weightsFromSquares (ampXsq E) (ampYsq E) E.c
  have hratio := elliptic_gap_ratio E hden l hgap
  intro heq
  have hleft : (energyY w l - energyX w l) /
      (energyZ w l - energyX w l) = 0 := by
    have hzero : energyY w l - energyX w l = 0 := sub_eq_zero.mpr heq
    rw [hzero]
    simp
  have hnum : refOmegaSq E * (E.Ry ^ 2 - E.Rx ^ 2) / 2 ≠ 0 := by
    apply div_ne_zero
    · exact mul_ne_zero (ne_of_gt (refOmegaSq_pos E)) (sub_ne_zero.mpr hR)
    · norm_num
  have hright : (refOmegaSq E * (E.Ry ^ 2 - E.Rx ^ 2) / 2) /
      (E.c ^ 2 - ampXsq E - ampYsq E / 2) ≠ 0 :=
    div_ne_zero hnum hden
  rw [hleft] at hratio
  exact hright hratio.symm

end ProjectionPhysics.EllipticRadiusPerturbation
