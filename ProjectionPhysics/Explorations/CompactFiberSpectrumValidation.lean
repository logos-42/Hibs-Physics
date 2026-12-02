-- ProjectionPhysics — CompactFiberSpectrumValidation：半角模谱验证的形式化
--
-- 本模块把 `scripts/compact_fiber_spectrum_scan.py` 的**结构性结论**写成 Lean 定理：
--   1. 奇数绕数 m=2n+1 给费米型闭包 σ=-1；
--   2. 奇数绕数的波数是半整数 (n+1/2)/R；
--   3. 三方向等权时，单量子激发三重简并；
--   4. 三方向质量比公式：
--        (E_y−E_x)/(E_z−E_x) = (w_y−w_x)/(w_z−w_x)
--      在 λ1≠λ0 且 w_z≠w_x 时成立；
--   5. 权重 (1,0.985,0.5) 给 0.03，但这只是权重敏感性，不是预言。
--
-- 边界：本模块不证明权重来自 Q_A，也不证明三味/PMNS/CP/截面。

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

import ProjectionPhysics.Explorations.CompactHiddenFiberMode

namespace ProjectionPhysics.CompactFiberSpectrumValidation

open ProjectionPhysics
open ProjectionPhysics.CompactHiddenFiberMode

/-- 任意奇数绕数不是偶数。 -/
lemma not_even_two_mul_add_one (n : ℤ) : ¬ Even (2 * n + 1) := by
  intro h
  rcases h with ⟨k, hk⟩
  omega

/-- 奇数绕数给费米型闭包符号。 -/
theorem odd_mode_closure_sign (n : ℤ) : modeClosureSign (2 * n + 1) = -1 := by
  exact modeClosureSign_odd (not_even_two_mul_add_one n)

/-- 奇数绕数给半整数波数。 -/
theorem odd_mode_wavenumber (R : ℝ) (hR : R ≠ 0) (n : ℤ) :
    modeWavenumber R (2 * n + 1) = ((n : ℝ) + 1 / 2) / R := by
  exact wavenumber_half_integer R hR n

/-- 三方向权重。 -/
structure ThreeDirectionWeights where
  wx : ℝ
  wy : ℝ
  wz : ℝ

/-- 两个局域谱值：基模与第一激发。 -/
structure TwoLevelSpectrum where
  lam0 : ℝ
  lam1 : ℝ

/-- 单量子激发能量：x 方向升一阶。 -/
def energyX (w : ThreeDirectionWeights) (l : TwoLevelSpectrum) : ℝ :=
  w.wx * l.lam1 + w.wy * l.lam0 + w.wz * l.lam0

/-- 单量子激发能量：y 方向升一阶。 -/
def energyY (w : ThreeDirectionWeights) (l : TwoLevelSpectrum) : ℝ :=
  w.wx * l.lam0 + w.wy * l.lam1 + w.wz * l.lam0

/-- 单量子激发能量：z 方向升一阶。 -/
def energyZ (w : ThreeDirectionWeights) (l : TwoLevelSpectrum) : ℝ :=
  w.wx * l.lam0 + w.wy * l.lam0 + w.wz * l.lam1

/-- 等权时三重简并。 -/
theorem equal_weights_triplet (w : ThreeDirectionWeights) (l : TwoLevelSpectrum)
    (hxy : w.wx = w.wy) (hyz : w.wy = w.wz) :
    energyX w l = energyY w l ∧ energyY w l = energyZ w l := by
  constructor
  · unfold energyX energyY
    rw [hxy]
    ring
  · unfold energyY energyZ
    rw [hyz]
    ring

/-- 单量子激发的质量比只由权重差给出。 -/
theorem gap_ratio (w : ThreeDirectionWeights) (l : TwoLevelSpectrum)
    (hden : w.wz - w.wx ≠ 0) (hgap : l.lam1 - l.lam0 ≠ 0) :
    (energyY w l - energyX w l) / (energyZ w l - energyX w l) =
      (w.wy - w.wx) / (w.wz - w.wx) := by
  have hy : energyY w l - energyX w l =
      (w.wy - w.wx) * (l.lam1 - l.lam0) := by
    unfold energyX energyY
    ring
  have hz : energyZ w l - energyX w l =
      (w.wz - w.wx) * (l.lam1 - l.lam0) := by
    unfold energyX energyZ
    ring
  rw [hy, hz]
  field_simp [hden, hgap]

/-- 示例权重给观察量级 0.03。 -/
def exampleWeights : ThreeDirectionWeights :=
  { wx := 1, wy := 0.985, wz := 0.5 }

def exampleLevels : TwoLevelSpectrum :=
  { lam0 := 0, lam1 := 1 }

theorem example_gap_ratio :
    (energyY exampleWeights exampleLevels - energyX exampleWeights exampleLevels) /
      (energyZ exampleWeights exampleLevels - energyX exampleWeights exampleLevels) = 0.03 := by
  have h := gap_ratio exampleWeights exampleLevels
    (by unfold exampleWeights; norm_num)
    (by unfold exampleLevels; norm_num)
  rw [h]
  unfold exampleWeights
  norm_num

/-- 这个 0.03 不是由半角模本身推出；权重仍是未推导量。 -/
def MassRatioFromHalfModeOnly : Prop := False

theorem mass_ratio_not_from_half_mode_only : ¬ MassRatioFromHalfModeOnly := by
  intro h
  exact h

end ProjectionPhysics.CompactFiberSpectrumValidation
