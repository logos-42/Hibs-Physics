-- ProjectionPhysics — PESPhasePlaneResonance：两平面半角共振
--
-- 本模块把 PESDimensionLock 的半角结构与 PPSCore 的相位共振接口接起来：
--   1. 两个平面相位取 θ/2 与 (θ+2π)/2；
--   2. 后者等于前者的相反数；
--   3. 因此两平面相位和为零，构成最小共振对；
--   4. 第三法向仍由 Clifford 乘积生成。
--
-- 不做物理数值预言。

import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

import ProjectionPhysics.Explorations.PPSCore
import ProjectionPhysics.Explorations.CriticalHalfSpin
import ProjectionPhysics.Explorations.PESDimensionLock

namespace ProjectionPhysics.PESPhasePlaneResonance

open ProjectionPhysics
open ProjectionPhysics.PPSCore
open ProjectionPhysics.CriticalHalfSpin
open ProjectionPhysics.PESDimensionLock
open ProjectionPhysics.VibrationStatistics
open PauliMathlib

/-- 两平面上的半角相位：第二平面相对第一平面多走 2π。 -/
noncomputable def halfAnglePlanePhase (θ : ℝ) : Fin 2 → ℂ :=
  fun i =>
    if i = 0 then
      Complex.exp ((θ / 2) * Complex.I)
    else
      Complex.exp (((θ + 2 * Real.pi) / 2) * Complex.I)

/-- 第二平面相位等于第一平面相位的相反数。 -/
theorem halfAnglePlanePhase_opposite (θ : ℝ) :
    halfAnglePlanePhase θ 1 = - halfAnglePlanePhase θ 0 := by
  unfold halfAnglePlanePhase
  have h := half_angle_phase_fermionic θ
  dsimp [ClosureFactor] at h
  simpa using h

/-- 两点支撑上的相位和为零。 -/
theorem halfAnglePlanePhase_sum_zero (θ : ℝ) :
    (∑ i ∈ ({0, 1} : Finset (Fin 2)), halfAnglePlanePhase θ i) = 0 := by
  have hopp := halfAnglePlanePhase_opposite θ
  rw [Finset.sum_insert]
  · rw [Finset.sum_singleton]
    rw [hopp]
    ring
  · simp

/-- 两平面半角相位构成最小共振对。 -/
theorem halfAnglePlanePhase_resonant (θ : ℝ) :
    PhaseResonant ({0, 1} : Finset (Fin 2)) (halfAnglePlanePhase θ) := by
  constructor
  · exact ⟨0, by simp⟩
  · exact halfAnglePlanePhase_sum_zero θ

/-- 共振对与涌现法向放在同一构造中。 -/
theorem plane_resonance_with_emergent_normal (θ : ℝ) :
    PhaseResonant ({0, 1} : Finset (Fin 2)) (halfAnglePlanePhase θ) ∧
    planeNormal pauliPlanePair = σ₃ := by
  exact ⟨halfAnglePlanePhase_resonant θ, pauli_planeNormal_eq_sigma3⟩

/-- 边界：本模块不声明真实物理平面或频率存在。 -/
def EmpiricalPlaneResonanceExists : Prop := False

theorem empirical_plane_resonance_not_asserted :
    ¬ EmpiricalPlaneResonanceExists := by
  intro h
  exact h

end ProjectionPhysics.PESPhasePlaneResonance
