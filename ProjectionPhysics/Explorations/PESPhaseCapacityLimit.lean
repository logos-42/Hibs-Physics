-- ProjectionPhysics — PESPhaseCapacityLimit：闭包符号容量不等于完整相位容量
--
-- 前面的符号全息容量界把每层压成一个闭包符号（±1），得到 q=2、容量 2^N。
-- 本轮攻击其隐含前提：闭包符号并不决定完整相位/频率。
--
-- 紧致模见证：m=1 与 m=3
--   1. 两者都是奇绕数，闭包符号都是 −1；
--   2. 但频率分别为 c/(2R) 与 3c/(2R)，在 c,R>0 时不同。
-- 因此闭包符号映射不是完整模状态映射；2^N 只数符号扇区，
-- 不数完整连续相位/频率信息。
--
-- 若要得到完整相位容量，必须额外声明每层相位如何离散化/粗粒化。
-- 不证明自然相位连续或离散；只证明闭包符号本身信息不足。

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

import ProjectionPhysics.Explorations.CompactHiddenFiberMode
import ProjectionPhysics.Explorations.PESHolographicCompactSlots

namespace ProjectionPhysics.PESPhaseCapacityLimit

open ProjectionPhysics
open ProjectionPhysics.CompactHiddenFiberMode
open ProjectionPhysics.PESHolographicCompactSlots

/-- 3 不是偶数（Int 版本）。 -/
lemma not_even_three_int : ¬ Even (3 : ℤ) := by
  intro h
  rcases h with ⟨k, hk⟩
  omega

/-- 紧致模 m=1 与 m=3 的闭包符号相同（都为 −1）。 -/
theorem odd_mode_closure_signs_equal :
    modeClosureSign (1 : ℤ) = modeClosureSign (3 : ℤ) := by
  simp [modeClosureSign, not_even_one_int, not_even_three_int]

/-- 紧致模 m=1 与 m=3 的频率不同（c,R>0 时）。 -/
theorem compactModeFrequency_one_ne_three (R c : ℝ)
    (hc : 0 < c) (hR : 0 < R) :
    compactModeFrequency R c 1 ≠ compactModeFrequency R c 3 := by
  intro h
  have hdiff :
      compactModeFrequency R c 3 - compactModeFrequency R c 1 = c / R := by
    unfold compactModeFrequency modeWavenumber
    norm_num
    field_simp [ne_of_gt hR]
    ring
  have hpos : 0 < c / R := div_pos hc hR
  linarith

/-- 闭包符号不是完整模状态的单射：
    存在两个不同频率的紧致模，却有相同闭包符号。 -/
theorem closure_sign_not_injective_on_modes (R c : ℝ)
    (hc : 0 < c) (hR : 0 < R) :
    ∃ m n : ℕ,
      modeClosureSign (m : ℤ) = modeClosureSign (n : ℤ) ∧
        compactModeFrequency R c m ≠ compactModeFrequency R c n := by
  refine ⟨1, 3, ?_, ?_⟩
  · exact odd_mode_closure_signs_equal
  · exact compactModeFrequency_one_ne_three R c hc hR

/-- 具体：同一闭包符号 −1 下，至少隐藏了 m=1 与 m=3 两个不同模。 -/
theorem same_sign_hides_distinct_modes (R c : ℝ)
    (hc : 0 < c) (hR : 0 < R) :
    modeClosureSign (1 : ℤ) = -1 ∧
      modeClosureSign (3 : ℤ) = -1 ∧
      compactModeFrequency R c 1 ≠ compactModeFrequency R c 3 := by
  refine ⟨?_, ?_, compactModeFrequency_one_ne_three R c hc hR⟩
  · simp [modeClosureSign, not_even_one_int]
  · simp [modeClosureSign, not_even_three_int]

/-- 边界：本模块不证明自然相位连续或离散，只说明闭包符号不足以编码完整模。 -/
def EmpiricalFullPhaseCapacityExists : Prop := False

theorem empirical_full_phase_capacity_not_asserted :
    ¬ EmpiricalFullPhaseCapacityExists := by
  intro h
  exact h

end ProjectionPhysics.PESPhaseCapacityLimit
