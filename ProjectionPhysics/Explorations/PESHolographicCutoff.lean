-- ProjectionPhysics — PESHolographicCutoff：物理截止参数 C 与符号全息容量
--
-- 上一轮留下：闭包律不定 N；容量给出 minSignDepth。本轮把“物理来源”
-- 压成一个明确的截止上界参数 C：实际可用的符号层数 N 必须满足 N≤C。
--
-- 证明：
--   1. 若符号型全息宇宙存在且 N≤C，则 L^d≤2^N≤2^C；
--   2. 因而 minSignDepth(L,d)≤N≤C；
--   3. 若 2^C<L^d，则任何 N≤C 的符号全息宇宙都不存在；
--   4. 具体 minSignDepth(10,3)=10；10^3 格宇宙要求 C≥10。
--
-- C 本身（频率截断/能量上限/带宽能级数）仍未从动力学推出，本模块只把
-- “缺少物理 N 来源”精确转成“缺少截止参数 C 的动力学来源”。

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

import ProjectionPhysics.Explorations.PESHolographicDepth

namespace ProjectionPhysics.PESHolographicCutoff

open ProjectionPhysics
open ProjectionPhysics.PESHolographicSignSource
open ProjectionPhysics.PESHolographicDepth

/-- 物理截止参数 C：最多允许 N 层嵌套符号状态。 -/
def DepthCutoff (N C : ℕ) : Prop :=
  N ≤ C

/-- 有 N 层且 N≤C 的符号全息宇宙，其容量不超过 2^C。 -/
theorem cutoff_capacity_ge_universe {L d N C : ℕ}
    (U : SignHolographicUniverse L d N) (hcut : DepthCutoff N C) :
    L ^ d ≤ 2 ^ C := by
  have hcard : L ^ d ≤ 2 ^ N := U.card_bound
  have hpow : 2 ^ N ≤ 2 ^ C :=
    Nat.pow_le_pow_right (by norm_num) hcut
  exact le_trans hcard hpow

/-- 截止必须不低于最小容量深度。 -/
theorem minSignDepth_le_cutoff_of_signUniverse {L d N C : ℕ}
    (U : SignHolographicUniverse L d N) (hcut : DepthCutoff N C) :
    minSignDepth L d ≤ C := by
  have hcap : SignDepthCaptures L d N := U.card_bound
  have hmin : minSignDepth L d ≤ N := minSignDepth_minimal hcap
  exact le_trans hmin hcut

/-- 若截止 C 低于最小容量深度，则所有 N≤C 的符号全息模型都不存在。 -/
theorem no_signUniverse_with_cutoff_below_min {L d C : ℕ}
    (hsmall : C < minSignDepth L d) :
    ∀ N : ℕ, DepthCutoff N C →
      ¬ Nonempty (SignHolographicUniverse L d N) := by
  intro N hcut ⟨U⟩
  have h := minSignDepth_le_cutoff_of_signUniverse U hcut
  omega

/-- 若 2^C 小于宇宙格点数，则截止 C 下不存在任何符号全息宇宙。 -/
theorem no_signUniverse_if_cutoff_capacity_small {L d C : ℕ}
    (hsmall : 2 ^ C < L ^ d) :
    ∀ N : ℕ, DepthCutoff N C →
      ¬ Nonempty (SignHolographicUniverse L d N) := by
  intro N hcut ⟨U⟩
  have h := cutoff_capacity_ge_universe U hcut
  omega

/-- 具体：10^3 格宇宙的最小符号容量深度是 10（因为 2^9=512<1000≤1024=2^10）。 -/
theorem minSignDepth_10_3_eq_10 : minSignDepth 10 3 = 10 := by
  apply le_antisymm
  · apply minSignDepth_minimal
    unfold SignDepthCaptures
    norm_num
  · by_contra hnot
    have hlt : minSignDepth 10 3 < 10 := by omega
    have hcap := minSignDepth_captures 10 3
    have hcap' : 1000 ≤ 2 ^ minSignDepth 10 3 := by
      simpa [SignDepthCaptures] using hcap
    have hpowle : 2 ^ minSignDepth 10 3 ≤ 2 ^ 9 :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h512 : 2 ^ 9 = 512 := by norm_num
    omega

/-- 10^3 格宇宙的符号全息模型要求物理截止至少 10 层。 -/
theorem cutoff_10_cubed_ge_10 {N C : ℕ}
    (U : SignHolographicUniverse 10 3 N) (hcut : DepthCutoff N C) :
    10 ≤ C := by
  have h := minSignDepth_le_cutoff_of_signUniverse U hcut
  have hmin : minSignDepth 10 3 = 10 := minSignDepth_10_3_eq_10
  omega

/-- 具体判死：截止 9 层无法承载 10^3 格宇宙的符号全息模型。 -/
theorem no_cutoff_9_for_10_cubed {N : ℕ}
    (U : SignHolographicUniverse 10 3 N)
    (hcut : DepthCutoff N 9) : False := by
  have h := cutoff_capacity_ge_universe U hcut
  norm_num at h

/-- 边界：本模块不证明自然存在物理截止 C，也不证明全息宇宙成立。 -/
def EmpiricalCutoffDynamicsExists : Prop := False

theorem empirical_cutoff_dynamics_not_asserted :
    ¬ EmpiricalCutoffDynamicsExists := by
  intro h
  exact h

end ProjectionPhysics.PESHolographicCutoff
