-- ProjectionPhysics — PESHolographicDepth：符号嵌套层数 N 的容量下界与来源缺口
--
-- 本轮攻击“层数 N 从哪里来”：
--   1. 闭包符号结构本身对任意 N 都有模型，因此闭包律不能唯一决定 N；
--   2. 若要求单点符号嵌套态无损编码 L^d 格宇宙，则 N 必须满足 L^d≤2^N；
--   3. 定义最小容量深度 minSignDepth(L,d)，证明它捕获容量、最小、单调；
--   4. 低于 minSignDepth 的层数不可能存在符号型全息编码。
--
-- 这只是容量下界，不证明物理层数 N 必须等于它，也不证明真实全息实现。

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

import ProjectionPhysics.Explorations.PESHolographicSignSource
import ProjectionPhysics.Explorations.PESHolographicUniverse

namespace ProjectionPhysics.PESHolographicDepth

open ProjectionPhysics
open ProjectionPhysics.PESHolographicSignSource
open ProjectionPhysics.PESHolographicUniverse
open ProjectionPhysics.HolographicSearchDimension

/-- 容量条件：N 层符号嵌套态足以捕获 L^d 个宇宙格点。 -/
def SignDepthCaptures (L d N : ℕ) : Prop :=
  L ^ d ≤ 2 ^ N

/-- SignDepthCaptures 的 Nat 不等式可判定。 -/
instance signDepthCaptures_decidable (L d N : ℕ) :
    Decidable (SignDepthCaptures L d N) := by
  unfold SignDepthCaptures
  infer_instance

/-- 若 N 层容量足够，则 N+1 层也足够。 -/
theorem signDepthCaptures_succ {L d N : ℕ}
    (h : SignDepthCaptures L d N) : SignDepthCaptures L d (N + 1) := by
  unfold SignDepthCaptures at h ⊢
  have hpow : 2 ^ N ≤ 2 ^ (N + 1) := by
    exact Nat.pow_le_pow_right (by norm_num) (Nat.le_succ N)
  exact le_trans h hpow

/-- 任意有限 L^d 都存在足够的符号层数（取 N=L^d 即可）。 -/
theorem exists_signDepthCaptures (L d : ℕ) :
    ∃ N : ℕ, SignDepthCaptures L d N := by
  refine ⟨L ^ d, ?_⟩
  unfold SignDepthCaptures
  exact le_of_lt (Nat.lt_two_pow_self (n := L ^ d))

/-- 最小容量深度：足够捕获 L^d 格宇宙的最小符号层数。 -/
noncomputable def minSignDepth (L d : ℕ) : ℕ :=
  Nat.find (exists_signDepthCaptures L d)

/-- minSignDepth 确实满足容量下界。 -/
theorem minSignDepth_captures (L d : ℕ) :
    SignDepthCaptures L d (minSignDepth L d) :=
  Nat.find_spec (exists_signDepthCaptures L d)

/-- minSignDepth 是最小的：任何足够的 N 都不小于它。 -/
theorem minSignDepth_minimal {L d N : ℕ}
    (h : SignDepthCaptures L d N) : minSignDepth L d ≤ N :=
  Nat.find_min' (exists_signDepthCaptures L d) h

/-- 低于 minSignDepth 的层数不可能捕获 L^d 格宇宙。 -/
theorem signDepthCaptures_false_of_lt_minSignDepth {L d N : ℕ}
    (hN : N < minSignDepth L d) : ¬ SignDepthCaptures L d N := by
  intro h
  have hle := minSignDepth_minimal h
  omega

/-- 宇宙状态数越多，最小符号深度单调不减。 -/
theorem minSignDepth_mono_of_card_le {L₁ d₁ L₂ d₂ : ℕ}
    (h : L₁ ^ d₁ ≤ L₂ ^ d₂) :
    minSignDepth L₁ d₁ ≤ minSignDepth L₂ d₂ := by
  apply minSignDepth_minimal
  unfold SignDepthCaptures
  exact le_trans h (minSignDepth_captures L₂ d₂)

/-- 低于最小容量深度时，符号型全息宇宙模型不存在。 -/
theorem no_signHolographicUniverse_below_minSignDepth {L d N : ℕ}
    (hN : N < minSignDepth L d) :
    ¬ Nonempty (SignHolographicUniverse L d N) := by
  rintro ⟨U⟩
  have hcap : SignDepthCaptures L d N := U.card_bound
  exact signDepthCaptures_false_of_lt_minSignDepth hN hcap

/-- 任意 N 都存在符号嵌套态：闭包律本身不排除任何层数。 -/
theorem signNestedState_nonempty (N : ℕ) : Nonempty (SignNestedState N) :=
  ⟨fun _ => (⟨1, by norm_num⟩ : ClosureSign)⟩

/-- 闭包符号结构本身不能唯一决定层数：至少 1 层与 2 层都可实现。 -/
theorem closure_alone_does_not_determine_depth :
    ∃ N M : ℕ, 0 < N ∧ 0 < M ∧ N ≠ M ∧
      Nonempty (SignNestedState N) ∧ Nonempty (SignNestedState M) := by
  refine ⟨1, 2, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · exact signNestedState_nonempty 1
  · exact signNestedState_nonempty 2

/-- 边界：本模块不证明物理层数 N 等于 minSignDepth，也不证明自然全息。 -/
def EmpiricalSignDepthMechanismExists : Prop := False

theorem empirical_sign_depth_mechanism_not_asserted :
    ¬ EmpiricalSignDepthMechanismExists := by
  intro h
  exact h

end ProjectionPhysics.PESHolographicDepth
