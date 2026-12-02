-- ProjectionPhysics — ContinuousVelocityEmbedding：离散种子进入连续速度读出
--
-- 离散整数 SpaceVelocity 不能精确给 w_x/w_y=79/94，
-- 但连续实数速度可以。本模块把连续速度读出层形式化：
--   RealSpaceVelocity c = (vx,vy,vz), vx²+vy²+vz²=c²
--   嵌入离散种子：整数 c² -> sqrt(c²)
--   连续权重：wx=vx²/c², wy=vy²/c², wz=vz²/c²
--   质量比仍由已有 gap_ratio 给出。
--
-- 这不是新本体，而是把离散投影种子放进连续/平均读出层。

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

import ProjectionPhysics.SpaceLightSpeed
import ProjectionPhysics.Explorations.CompactFiberSpectrumValidation
import ProjectionPhysics.Explorations.DiscreteVelocityTiltCheck

namespace ProjectionPhysics.ContinuousVelocityEmbedding

open ProjectionPhysics
open ProjectionPhysics.CompactFiberSpectrumValidation

/-- 连续实数三方向速度：总速模为 c。 -/
structure RealSpaceVelocity (c : ℝ) where
  x : ℝ
  y : ℝ
  z : ℝ
  speed_squared : x ^ 2 + y ^ 2 + z ^ 2 = c ^ 2

/-- 从离散 SpaceVelocity 嵌入连续层。 -/
noncomputable def embedSpaceVelocity {c2 : ℤ} (_hc2 : c2 ≠ 0)
    (v : SpaceVelocity c2) : RealSpaceVelocity (Real.sqrt (c2 : ℝ)) where
  x := (v.x : ℝ)
  y := (v.y : ℝ)
  z := (v.z : ℝ)
  speed_squared := by
    have hnonnegZ : 0 ≤ c2 := by
      rw [← v.speed_squared]
      nlinarith [sq_nonneg v.x, sq_nonneg v.y, sq_nonneg v.z]
    have hnonnegR : 0 ≤ (c2 : ℝ) := by exact_mod_cast hnonnegZ
    have hcast : ((v.x : ℝ) ^ 2 + (v.y : ℝ) ^ 2 + (v.z : ℝ) ^ 2) = (c2 : ℝ) := by
      have h := congrArg (fun n : ℤ => (n : ℝ)) v.speed_squared
      norm_num at h
      ring_nf at h ⊢
      exact h
    rw [hcast, Real.sq_sqrt hnonnegR]

/-- 连续速度权重。 -/
noncomputable def realVelocityWeights {c : ℝ} (_hc : c ≠ 0)
    (v : RealSpaceVelocity c) : ThreeDirectionWeights :=
  { wx := v.x ^ 2 / c ^ 2
    wy := v.y ^ 2 / c ^ 2
    wz := v.z ^ 2 / c ^ 2 }

theorem realWeights_sum {c : ℝ} (hc : c ≠ 0) (v : RealSpaceVelocity c) :
    (realVelocityWeights hc v).wx +
      (realVelocityWeights hc v).wy +
      (realVelocityWeights hc v).wz = 1 := by
  unfold realVelocityWeights
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  field_simp [hc2]
  rw [v.speed_squared]

theorem realWeights_nonneg {c : ℝ} (hc : c ≠ 0) (v : RealSpaceVelocity c) :
    0 ≤ (realVelocityWeights hc v).wx ∧
    0 ≤ (realVelocityWeights hc v).wy ∧
    0 ≤ (realVelocityWeights hc v).wz := by
  unfold realVelocityWeights
  have hc2pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  constructor
  · positivity
  constructor <;> positivity

theorem realWeights_z_sub_x {c : ℝ} (hc : c ≠ 0) (v : RealSpaceVelocity c) :
    (realVelocityWeights hc v).wz - (realVelocityWeights hc v).wx =
      (v.z ^ 2 - v.x ^ 2) / c ^ 2 := by
  unfold realVelocityWeights
  ring

theorem realWeights_y_sub_x {c : ℝ} (hc : c ≠ 0) (v : RealSpaceVelocity c) :
    (realVelocityWeights hc v).wy - (realVelocityWeights hc v).wx =
      (v.y ^ 2 - v.x ^ 2) / c ^ 2 := by
  unfold realVelocityWeights
  ring

/-- 连续速度质量比。 -/
theorem realVelocity_gap_ratio {c : ℝ} (hc : c ≠ 0) (v : RealSpaceVelocity c)
    (hzx : v.z ^ 2 - v.x ^ 2 ≠ 0)
    (l : TwoLevelSpectrum) (hgap : l.lam1 - l.lam0 ≠ 0) :
    (energyY (realVelocityWeights hc v) l - energyX (realVelocityWeights hc v) l) /
      (energyZ (realVelocityWeights hc v) l - energyX (realVelocityWeights hc v) l) =
      (v.y ^ 2 - v.x ^ 2) / (v.z ^ 2 - v.x ^ 2) := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hwden : (realVelocityWeights hc v).wz - (realVelocityWeights hc v).wx ≠ 0 := by
    rw [realWeights_z_sub_x hc v]
    exact div_ne_zero hzx hc2
  have h := gap_ratio (realVelocityWeights hc v) l hwden hgap
  rw [h]
  rw [realWeights_y_sub_x hc v, realWeights_z_sub_x hc v]
  field_simp [hc2]

/-- 显式观察层连续速度：实现 wx/wy=79/94。 -/
noncomputable def observedContinuousVelocity : RealSpaceVelocity 1 where
  x := Real.sqrt (79 / 752)
  y := Real.sqrt (94 / 752)
  z := Real.sqrt (579 / 752)
  speed_squared := by
    rw [Real.sq_sqrt, Real.sq_sqrt, Real.sq_sqrt] <;> norm_num

theorem observedContinuousVelocity_weight_ratio :
    (realVelocityWeights (by norm_num : (1 : ℝ) ≠ 0) observedContinuousVelocity).wx /
      (realVelocityWeights (by norm_num : (1 : ℝ) ≠ 0) observedContinuousVelocity).wy = 79 / 94 := by
  unfold realVelocityWeights observedContinuousVelocity
  rw [Real.sq_sqrt, Real.sq_sqrt] <;> norm_num

/-- 连续嵌入包：离散种子、连续读出、观测约束三层分开。 -/
structure ContinuousEmbeddingPackage where
  latticeSpeedSquared : ℤ
  hc2 : latticeSpeedSquared ≠ 0
  seed : SpaceVelocity latticeSpeedSquared
  continuum : RealSpaceVelocity (Real.sqrt (latticeSpeedSquared : ℝ))

noncomputable def embedPackage {c2 : ℤ} (hc2 : c2 ≠ 0) (v : SpaceVelocity c2) :
    ContinuousEmbeddingPackage :=
  { latticeSpeedSquared := c2
    hc2 := hc2
    seed := v
    continuum := embedSpaceVelocity hc2 v }

/-- 边界：连续实现不是 φ 的第一原理值。 -/
def ContinuousLayerDerivesObservedRatio : Prop := False

theorem continuous_layer_not_derive_observed_ratio :
    ¬ ContinuousLayerDerivesObservedRatio := by
  intro h
  exact h

end ProjectionPhysics.ContinuousVelocityEmbedding
