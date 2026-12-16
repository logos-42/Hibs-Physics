-- ProjectionPhysics — PESHolographicSignSource：闭包符号空间为何只有两类
--
-- 本模块攻击上一轮留下的 q 来源问题：
--   1. 闭包符号 σ 满足 σ²=1 ⟹ σ=±1，至多两类；
--   2. 2π 与 4π 的旋量相位分别为 −I 与 I，确实给出两类不同端点；
--   3. 因此“符号型嵌套层”的 q=2 不是自由参数，而是闭包结构逼出的。
--
-- 这不证明任意相位层都只能有 q=2；连续相位粗粒化仍可给其他 q。
-- 也不证明层数 N 的物理来源。

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

import ProjectionPhysics.PauliMathlib
import ProjectionPhysics.Explorations.PESDimensionLock
import ProjectionPhysics.Explorations.PESHolographicUniverse

namespace ProjectionPhysics.PESHolographicSignSource

open ProjectionPhysics
open PauliMathlib
open ProjectionPhysics.PESDimensionLock
open ProjectionPhysics.PESHolographicNestedPoint
open ProjectionPhysics.PESHolographicUniverse
open ProjectionPhysics.HolographicSearchDimension

/-- 实数闭包符号空间：满足 σ²=1 的符号。 -/
abbrev ClosureSign := {σ : ℝ // σ ^ 2 = 1}

/-- 实数中平方为 1 的符号只能是 +1 或 −1。 -/
theorem closureSign_eq_one_or_neg_one {σ : ℝ} (h : σ ^ 2 = 1) :
    σ = 1 ∨ σ = -1 := by
  have hfac : (σ - 1) * (σ + 1) = 0 := by
    have hcalc : (σ - 1) * (σ + 1) = σ ^ 2 - 1 := by ring
    rw [hcalc, h]
    ring
  rcases mul_eq_zero.mp hfac with h1 | h1
  · left
    linarith
  · right
    linarith

/-- 闭包符号空间与 Fin 2 的显式等价：恰有两个符号。 -/
noncomputable def closureSignEquivFin2 : ClosureSign ≃ Fin 2 where
  toFun s := if s.1 = 1 then (0 : Fin 2) else 1
  invFun i :=
    if i = (0 : Fin 2) then ⟨1, by norm_num⟩ else ⟨-1, by norm_num⟩
  left_inv s := by
    rcases closureSign_eq_one_or_neg_one s.2 with h | h
    · apply Subtype.ext
      simp [h]
    · have hval : s.1 = -1 := h
      apply Subtype.ext
      simp only [hval]
      norm_num
  right_inv i := by
    fin_cases i <;> norm_num

/-- ClosureSign 是有限类型。 -/
noncomputable instance : Fintype ClosureSign :=
  Fintype.ofEquiv (Fin 2) closureSignEquivFin2.symm

/-- 闭包符号空间基数恰为 2。 -/
theorem closureSign_card : Fintype.card ClosureSign = 2 := by
  have h := Fintype.card_congr closureSignEquivFin2
  simpa using h

/-- 两个闭包符号 +1 与 −1 都存在。 -/
theorem closureSign_two_values_exist :
    (∃ s : ClosureSign, s.1 = 1) ∧ (∃ s : ClosureSign, s.1 = -1) := by
  constructor
  · exact ⟨⟨1, by norm_num⟩, rfl⟩
  · exact ⟨⟨-1, by norm_num⟩, rfl⟩

/-- 2π 与 4π 的旋量端点不同，给出至少两类闭包行为。 -/
theorem spinor_closure_endpoints_distinct :
    spinorPhase (2 * Real.pi) ≠ spinorPhase (4 * Real.pi) := by
  rw [spinorPhase_two_pi, spinorPhase_four_pi]
  intro h
  have h00 := congrArg (fun M : Mat2C => M 0 0) h
  have h10 : (-1 : ℂ) = 1 := by
    simpa [Matrix.one_apply, Matrix.neg_apply] using h00
  norm_num at h10

/-- 闭包符号来源定理：至多两类 + 实际存在两类 + 2π/4π 端点不同。 -/
theorem closure_sign_source_q_two :
    Fintype.card ClosureSign = 2 ∧
    (∃ s : ClosureSign, s.1 = 1) ∧
    (∃ s : ClosureSign, s.1 = -1) ∧
    spinorPhase (2 * Real.pi) ≠ spinorPhase (4 * Real.pi) := by
  exact ⟨closureSign_card, closureSign_two_values_exist.1,
    closureSign_two_values_exist.2, spinor_closure_endpoints_distinct⟩

/-- 符号型嵌套态：每层只记录一个闭包符号，因此每层有 2 态。 -/
abbrev SignNestedState (N : ℕ) := Fin N → ClosureSign

/-- 符号型嵌套单点容量为 2^N。 -/
theorem signNestedState_card (N : ℕ) :
    Fintype.card (SignNestedState N) = 2 ^ N := by
  simp [SignNestedState, closureSign_card]

/-- 符号型全息宇宙：宇宙格点被有限层符号嵌套态无损编码。 -/
structure SignHolographicUniverse (L d N : ℕ) where
  encoding : HolographicEncoding (UniverseGrid L d) (SignNestedState N)

/-- 符号型全息宇宙的容量必要条件：L^d ≤ 2^N。 -/
theorem SignHolographicUniverse.card_bound {L d N : ℕ}
    (U : SignHolographicUniverse L d N) :
    L ^ d ≤ 2 ^ N := by
  have h := holographic_card_le U.encoding
  simpa [universeGrid_card L d, signNestedState_card N] using h

/-- 10^3 格宇宙不能由 9 层符号嵌套单点无损编码。 -/
theorem no_sign_9_level_point_for_10_cubed_universe
    (U : SignHolographicUniverse 10 3 9) : False := by
  have h := U.card_bound
  norm_num at h

/-- 边界：本模块不证明层数 N 的物理来源，也不证明自然实现符号全息。 -/
def EmpiricalSignHolographicSourceExists : Prop := False

theorem empirical_sign_holographic_source_not_asserted :
    ¬ EmpiricalSignHolographicSourceExists := by
  intro h
  exact h

end ProjectionPhysics.PESHolographicSignSource
