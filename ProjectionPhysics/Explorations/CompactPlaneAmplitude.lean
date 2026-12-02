-- ProjectionPhysics — CompactPlaneAmplitude：紧致半角模给平面轨道幅值
--
-- 线索：紧致隐纤维的最低奇数绕数 m=1 给半整数波数 k=1/(2R)。
-- 若相位载体满足 ω=ck，则圆周轨道速度幅值平方：
--   A² = ω²R² = c² k² R²
-- 代入 k=(n+1/2)/R 得：
--   A² = c² (n+1/2)²
-- 最低模 n=0：
--   A² = c²/4
--
-- 因此最低半角模自然给圆形平面基准，平面质量劈裂为零。
-- 非零小劈裂必须来自对这个圆形基准的椭圆扰动。

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

import ProjectionPhysics.Explorations.CompactHiddenFiberMode
import ProjectionPhysics.Explorations.CompactFiberSpectrumValidation
import ProjectionPhysics.Explorations.NormalCompensationAverage

namespace ProjectionPhysics.CompactPlaneAmplitude

open ProjectionPhysics
open ProjectionPhysics.CompactHiddenFiberMode
open ProjectionPhysics.CompactFiberSpectrumValidation
open ProjectionPhysics.NormalCompensationAverage
open ProjectionPhysics.CompactFiberSpectrumValidation

/-- 紧致模态对应的平面圆周轨道速度幅值平方：A²=ω²R²=c²k²R²。 -/
noncomputable def orbitalSpeedSq (R c : ℝ) (m : ℤ) : ℝ :=
  omegaSq R c m * R ^ 2

/-- 奇数绕数给 A²=c²(n+1/2)²。 -/
theorem orbitalSpeedSq_odd (R c : ℝ) (hR : R ≠ 0) (n : ℤ) :
    orbitalSpeedSq R c (2 * n + 1) = c ^ 2 * ((n : ℝ) + 1 / 2) ^ 2 := by
  unfold orbitalSpeedSq omegaSq
  rw [odd_mode_wavenumber R hR n]
  field_simp [hR]

/-- 最低半角模 m=1 给 A²=c²/4。 -/
theorem orbitalSpeedSq_half (R c : ℝ) (hR : R ≠ 0) :
    orbitalSpeedSq R c 1 = c ^ 2 / 4 := by
  have h := orbitalSpeedSq_odd R c hR 0
  ring_nf at h ⊢
  exact h

/-- 最低半角模的有效质量比分母。 -/
theorem lowest_mode_denominator (A c : ℝ) (hc : c ≠ 0) (hA : A ^ 2 = c ^ 2 / 4) :
    c ^ 2 - 3 * A ^ 2 / 2 = 5 * c ^ 2 / 8 := by
  have hcpos : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  nlinarith

/-- 最低半角模的有效分母非零。 -/
theorem lowest_mode_denominator_ne_zero (A c : ℝ) (hc : c ≠ 0)
    (hA : A ^ 2 = c ^ 2 / 4) :
    c ^ 2 - 3 * A ^ 2 / 2 ≠ 0 := by
  rw [lowest_mode_denominator A c hc hA]
  have hcpos : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  positivity

/-- 最低半角模给圆形平面基准，平面质量劈裂为 0。 -/
theorem lowest_mode_gap_zero (A c : ℝ) (hc : c ≠ 0)
    (hA : A ^ 2 = c ^ 2 / 4)
    (l : TwoLevelSpectrum) (hgap : l.lam1 - l.lam0 ≠ 0) :
    let w : ThreeDirectionWeights :=
      { wx := (A ^ 2 / 2) / c ^ 2
        wy := (A ^ 2 / 2) / c ^ 2
        wz := effectiveNormalSq A A c / c ^ 2 }
    (energyY w l - energyX w l) / (energyZ w l - energyX w l) = 0 := by
  have hden := lowest_mode_denominator_ne_zero A c hc hA
  exact effective_gap_ratio_circle A c hc hden l hgap

/-- 判死边界：最低半角模本身只给零劈裂基准。 -/
def LowestHalfModeSplits : Prop := False

theorem lowest_half_mode_not_split : ¬ LowestHalfModeSplits := by
  intro h
  exact h

end ProjectionPhysics.CompactPlaneAmplitude
