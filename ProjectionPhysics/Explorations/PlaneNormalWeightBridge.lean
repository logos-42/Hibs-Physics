-- ProjectionPhysics — PlaneNormalWeightBridge：平面双子方向 / 法向方向的结构桥
--
-- 线索汇总后的最干净推进：
--   1. Pauli/Clifford 已证：σ₁,σ₂ 是反交换的平面生成元；σ₃ 由 σ₁σ₂ 涌现，
--      所以 z 不是新本体，是平面运动乘积给出的法向。
--   2. SLS1 已证：SpaceVelocity 只有三方向分量，模平方固定为 c²。
--   3. VelocityWeightDerivation 已证：w_i = v_i²/c²，且质量比由速度平方差给出。
--
-- 本模块把三件事接起来：
--   · 明确“平面 pair / 法向”的代数是已有定理，不是新本体；
--   · 给出 SLS1 中 x/y 可对称、z 可不同的显式速度见证；
--   · 证明速度平方相等 ⟺ 权重相等，并给出具体例子的权重差。

import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

import ProjectionPhysics.SpaceLightSpeed
import ProjectionPhysics.PauliMathlib
import ProjectionPhysics.Explorations.VelocityWeightDerivation

namespace ProjectionPhysics.PlaneNormalWeightBridge

open ProjectionPhysics
open ProjectionPhysics.VelocityWeightDerivation

/-- 平面生成元的 Clifford 关系：σ₁σ₂ + σ₂σ₁ = 0。 -/
theorem plane_pair_anticommutes :
    PauliMathlib.σ₁ * PauliMathlib.σ₂ + PauliMathlib.σ₂ * PauliMathlib.σ₁ = 0 := by
  exact PauliMathlib.sigma1_sigma2_anticommute

/-- 法向生成元由平面双子方向乘积涌现。 -/
theorem normal_axis_from_plane_pair :
    PauliMathlib.σ₃ = (-Complex.I : ℂ) • (PauliMathlib.σ₁ * PauliMathlib.σ₂) := by
  exact PauliMathlib.sigma3_from_sigma12

/-- 平面/法向不是新本体：这两条已有代数关系同时成立。 -/
theorem plane_normal_algebra_is_existing :
    (PauliMathlib.σ₁ * PauliMathlib.σ₂ + PauliMathlib.σ₂ * PauliMathlib.σ₁ = 0) ∧
    PauliMathlib.σ₃ = (-Complex.I : ℂ) • (PauliMathlib.σ₁ * PauliMathlib.σ₂) := by
  exact ⟨plane_pair_anticommutes, normal_axis_from_plane_pair⟩

/-- 速度平方相等则权重相等。 -/
theorem equal_velocity_squares_equal_weights {c2 : ℤ} (hc2 : c2 ≠ 0)
    (v : SpaceVelocity c2) (hxy : (v.x : ℝ) ^ 2 = (v.y : ℝ) ^ 2) :
    (weightsFromSpaceVelocity hc2 v).wx = (weightsFromSpaceVelocity hc2 v).wy := by
  unfold weightsFromSpaceVelocity
  rw [hxy]

/-- 速度平方不同则权重不同。 -/
theorem different_velocity_squares_different_weights {c2 : ℤ} (hc2 : c2 ≠ 0)
    (v : SpaceVelocity c2) (hxy : (v.x : ℝ) ^ 2 ≠ (v.y : ℝ) ^ 2) :
    (weightsFromSpaceVelocity hc2 v).wx ≠ (weightsFromSpaceVelocity hc2 v).wy := by
  unfold weightsFromSpaceVelocity
  intro h
  have hc2R : (c2 : ℝ) ≠ 0 := intCast_ne_zero hc2
  field_simp [hc2R] at h
  exact hxy h

/-- SLS1 中一个显式见证：平面双子方向等速平方，法向不同。 -/
noncomputable def planeSymmetricVelocity : SpaceVelocity (9 : ℤ) :=
  triDirectionalSpace (9 : ℤ) 2 2 1 (by norm_num)

theorem planeSymmetricVelocity_x_sq_eq_y_sq :
    ((planeSymmetricVelocity.x : ℝ) ^ 2) =
      ((planeSymmetricVelocity.y : ℝ) ^ 2) := by
  norm_num [planeSymmetricVelocity, triDirectionalSpace]

theorem planeSymmetricVelocity_z_sq_ne_x_sq :
    ((planeSymmetricVelocity.z : ℝ) ^ 2) ≠
      ((planeSymmetricVelocity.x : ℝ) ^ 2) := by
  norm_num [planeSymmetricVelocity, triDirectionalSpace]

noncomputable def planeSymmetricWeights : CompactFiberSpectrumValidation.ThreeDirectionWeights :=
  weightsFromSpaceVelocity (c2 := 9) (by norm_num) planeSymmetricVelocity

theorem planeSymmetricWeights_x_eq_y :
    planeSymmetricWeights.wx = planeSymmetricWeights.wy := by
  exact equal_velocity_squares_equal_weights (c2 := 9) (by norm_num)
    planeSymmetricVelocity planeSymmetricVelocity_x_sq_eq_y_sq

theorem planeSymmetricWeights_z_ne_x :
    planeSymmetricWeights.wz ≠ planeSymmetricWeights.wx := by
  unfold planeSymmetricWeights
  intro hw
  have hc2R : ((9 : ℤ) : ℝ) ≠ 0 := by norm_num
  have hz : ((planeSymmetricVelocity.z : ℝ) ^ 2) =
      ((planeSymmetricVelocity.x : ℝ) ^ 2) := by
    unfold weightsFromSpaceVelocity at hw
    field_simp [hc2R] at hw
    exact hw
  exact planeSymmetricVelocity_z_sq_ne_x_sq hz

/-- 判死边界：该模块只区分结构角色，不推出具体 0.03。 -/
def NumericalMassRatioFromPlaneNormalBridge : Prop := False

theorem numerical_mass_ratio_not_from_plane_normal_bridge :
    ¬ NumericalMassRatioFromPlaneNormalBridge := by
  intro h
  exact h

end ProjectionPhysics.PlaneNormalWeightBridge
