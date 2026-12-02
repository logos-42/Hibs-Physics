-- ProjectionPhysics — PlaneNormalLadder：平面/法向阶梯的干净待办推导
--
-- 本模块推进三件事：
--   1. x/y 平面双子方向可交换：交换 SpaceVelocity 的 x,y 不改变 SLS1 约束，
--      权重与能量 X/Y 同步交换；若 v_x²=v_y²，则两平面方向严格简并。
--   2. z 是 Clifford 法向，不是平面方向：σ₃≠σ₁、σ₃≠σ₂，且 σ₃ 由 σ₁σ₂ 涌现。
--   3. 方向→质量能量映射：定义三方向到能量 X/Y/Z 的映射，并证明
--      平面简并与法向劈裂在映射下成立。
--
-- 边界：本模块不推出具体 (v_x,v_y,v_z)、0.03 数值、PMNS 角、CP 或弱手征。

import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

import ProjectionPhysics.SpaceLightSpeed
import ProjectionPhysics.PauliMathlib
import ProjectionPhysics.Explorations.VelocityWeightDerivation
import ProjectionPhysics.Explorations.PlaneNormalWeightBridge

namespace ProjectionPhysics.PlaneNormalLadder

open ProjectionPhysics
open ProjectionPhysics.VelocityWeightDerivation
open ProjectionPhysics.PlaneNormalWeightBridge
open ProjectionPhysics.CompactFiberSpectrumValidation

/-- 交换空间速度的平面分量 x/y，保持法向 z。 -/
def swapPlaneXY {c2 : ℤ} (v : SpaceVelocity c2) : SpaceVelocity c2 :=
  { x := v.y
    y := v.x
    z := v.z
    speed_squared := by
      calc
        v.y * v.y + v.x * v.x + v.z * v.z
            = v.x * v.x + v.y * v.y + v.z * v.z := by ring
        _ = c2 := v.speed_squared }

theorem swapPlaneXY_involutive {c2 : ℤ} (v : SpaceVelocity c2) :
    swapPlaneXY (swapPlaneXY v) = v := by
  cases v
  simp [swapPlaneXY]

theorem weights_swapPlaneXY {c2 : ℤ} (hc2 : c2 ≠ 0) (v : SpaceVelocity c2) :
    weightsFromSpaceVelocity hc2 (swapPlaneXY v) =
      { wx := (weightsFromSpaceVelocity hc2 v).wy
        wy := (weightsFromSpaceVelocity hc2 v).wx
        wz := (weightsFromSpaceVelocity hc2 v).wz } := by
  rfl

/-- 平面交换把 energyX 变成 energyY。 -/
theorem energyX_swapPlaneXY_eq_energyY {c2 : ℤ} (hc2 : c2 ≠ 0)
    (v : SpaceVelocity c2) (l : TwoLevelSpectrum) :
    energyX (weightsFromSpaceVelocity hc2 (swapPlaneXY v)) l =
      energyY (weightsFromSpaceVelocity hc2 v) l := by
  rw [weights_swapPlaneXY]
  unfold energyX energyY
  ring

theorem energyY_swapPlaneXY_eq_energyX {c2 : ℤ} (hc2 : c2 ≠ 0)
    (v : SpaceVelocity c2) (l : TwoLevelSpectrum) :
    energyY (weightsFromSpaceVelocity hc2 (swapPlaneXY v)) l =
      energyX (weightsFromSpaceVelocity hc2 v) l := by
  rw [weights_swapPlaneXY]
  unfold energyX energyY
  ring

/-- Clifford 法向不等于平面方向：矩阵左上角即可区分。 -/
theorem sigma3_ne_sigma1 : PauliMathlib.σ₃ ≠ PauliMathlib.σ₁ := by
  intro h
  have h00 := congrArg (fun M : PauliMathlib.Mat2C => M 0 0) h
  norm_num [PauliMathlib.σ₃, PauliMathlib.σ₁] at h00

theorem sigma3_ne_sigma2 : PauliMathlib.σ₃ ≠ PauliMathlib.σ₂ := by
  intro h
  have h00 := congrArg (fun M : PauliMathlib.Mat2C => M 0 0) h
  norm_num [PauliMathlib.σ₃, PauliMathlib.σ₂] at h00

/-- 法向结构完整线索。 -/
theorem normal_axis_clifford_signature :
    PauliMathlib.σ₃ ≠ PauliMathlib.σ₁ ∧
    PauliMathlib.σ₃ ≠ PauliMathlib.σ₂ ∧
    PauliMathlib.σ₃ = (-Complex.I : ℂ) • (PauliMathlib.σ₁ * PauliMathlib.σ₂) := by
  exact ⟨sigma3_ne_sigma1, sigma3_ne_sigma2, PauliMathlib.sigma3_from_sigma12⟩

/-- 结构方向：两个平面方向 + 一个法向。不是外部写入的 Fin 3。 -/
inductive PlaneNormalDirection where
  | planeX
  | planeY
  | normal
  deriving DecidableEq

/-- 结构方向是有限类型：两个平面方向 + 一个法向。 -/
instance : Fintype PlaneNormalDirection where
  elems := { .planeX, .planeY, .normal }
  complete := by
    intro d
    cases d <;> simp

/-- 方向到质量能量的映射。 -/
def energyAt (w : ThreeDirectionWeights) (l : TwoLevelSpectrum) :
    PlaneNormalDirection → ℝ
  | .planeX => energyX w l
  | .planeY => energyY w l
  | .normal => energyZ w l

theorem energyAt_planeX (w : ThreeDirectionWeights) (l : TwoLevelSpectrum) :
    energyAt w l .planeX = energyX w l := rfl

theorem energyAt_planeY (w : ThreeDirectionWeights) (l : TwoLevelSpectrum) :
    energyAt w l .planeY = energyY w l := rfl

theorem energyAt_normal (w : ThreeDirectionWeights) (l : TwoLevelSpectrum) :
    energyAt w l .normal = energyZ w l := rfl

/-- 平面双子方向等速平方 → 方向能量简并。 -/
theorem plane_directions_degenerate {c2 : ℤ} (hc2 : c2 ≠ 0)
    (v : SpaceVelocity c2) (l : TwoLevelSpectrum)
    (hxy : (v.x : ℝ) ^ 2 = (v.y : ℝ) ^ 2) :
    energyAt (weightsFromSpaceVelocity hc2 v) l .planeX =
      energyAt (weightsFromSpaceVelocity hc2 v) l .planeY := by
  change energyX (weightsFromSpaceVelocity hc2 v) l =
    energyY (weightsFromSpaceVelocity hc2 v) l
  exact (equal_velocity_squares_give_equal_energies hc2 v l hxy).symm

/-- 法向速度平方不同 → 法向能量与平面 X 能量劈裂。 -/
theorem normal_direction_splits {c2 : ℤ} (hc2 : c2 ≠ 0)
    (v : SpaceVelocity c2) (l : TwoLevelSpectrum)
    (hzx : (v.z : ℝ) ^ 2 - (v.x : ℝ) ^ 2 ≠ 0)
    (hgap : l.lam1 - l.lam0 ≠ 0) :
    energyAt (weightsFromSpaceVelocity hc2 v) l .normal ≠
      energyAt (weightsFromSpaceVelocity hc2 v) l .planeX := by
  let w := weightsFromSpaceVelocity hc2 v
  have hc2R : (c2 : ℝ) ≠ 0 := intCast_ne_zero hc2
  have hden : w.wz - w.wx ≠ 0 := by
    dsimp [w]
    rw [weight_z_sub_x hc2 v]
    exact div_ne_zero hzx hc2R
  have hdiff_formula : energyZ w l - energyX w l =
      (w.wz - w.wx) * (l.lam1 - l.lam0) := by
    unfold energyX energyZ
    ring
  intro heq
  have hzero : energyZ w l - energyX w l = 0 := sub_eq_zero.mpr heq
  rw [hdiff_formula] at hzero
  exact (mul_ne_zero hden hgap) hzero

/-- 干净边界：具体数值和味映射仍未推出。 -/
def NumericalFlavourMappingFromPlaneNormal : Prop := False

theorem numerical_flavour_mapping_not_from_plane_normal :
    ¬ NumericalFlavourMappingFromPlaneNormal := by
  intro h
  exact h

end ProjectionPhysics.PlaneNormalLadder
