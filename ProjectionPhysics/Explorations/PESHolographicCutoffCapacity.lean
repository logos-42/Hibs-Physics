-- ProjectionPhysics — PESHolographicCutoffCapacity：紧致截止到闭式容量上界
--
-- 上一轮得到：
--   (N-1)·c/(2R) ≤ Ω
-- 本轮把它化成显式层数界：
--   N ≤ floor(2RΩ/c) + 1.
-- 因此紧致频率梯 + 符号全息容量给：
--   L^d ≤ 2^N ≤ 2^(floor(2RΩ/c)+1).
--
-- 这是“截止 Ω”进入公式后的闭式容量界；Ω 的动力学来源仍未证明。

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic

import ProjectionPhysics.Explorations.PESHolographicCompactSlots

namespace ProjectionPhysics.PESHolographicCutoffCapacity

open ProjectionPhysics
open ProjectionPhysics.PESHolographicSignSource
open ProjectionPhysics.PESHolographicDepth
open ProjectionPhysics.PESHolographicCompactSlots

/-- 紧致半径 R、速度 c、截止 Ω 下允许的最大符号层数量级上界。 -/
noncomputable def compactDepthBound (R c Ω : ℝ) : ℕ :=
  Nat.floor ((2 * R * Ω) / c) + 1

/-- 紧致频率梯的层数不超过 compactDepthBound。 -/
theorem compact_ladder_depth_le_bound {R c Ω : ℝ} {m0 N : ℕ}
    (hc : 0 < c) (hR : 0 < R) (hN : 0 < N)
    (hcut : ∀ i : Fin N,
      compactFrequencyLadder R c m0 N i ≤ Ω) :
    N ≤ compactDepthBound R c Ω := by
  have hgap := compactFrequencyLadder_gap_bound R c Ω m0 N hc hR hN hcut
  have hfacPos : 0 < (2 * R) / c := by positivity
  have hmul := mul_le_mul_of_nonneg_right hgap (le_of_lt hfacPos)
  have hsimp :
      (((N - 1 : ℕ) : ℝ) * (c / (2 * R))) * ((2 * R) / c) =
        ((N - 1 : ℕ) : ℝ) := by
    field_simp [ne_of_gt hc, ne_of_gt hR]
  have hreal : ((N - 1 : ℕ) : ℝ) ≤ (2 * R * Ω) / c := by
    calc
      ((N - 1 : ℕ) : ℝ)
          = (((N - 1 : ℕ) : ℝ) * (c / (2 * R))) * ((2 * R) / c) := by
              rw [hsimp]
      _ ≤ Ω * ((2 * R) / c) := hmul
      _ = (2 * R * Ω) / c := by ring
  have hnat : N - 1 ≤ Nat.floor ((2 * R * Ω) / c) :=
    Nat.le_floor hreal
  unfold compactDepthBound
  omega

/-- 闭式全息容量上界：宇宙可区分格点数受紧致参数直接限制。 -/
theorem universe_card_le_compactDepthBound {L d N : ℕ} {R c Ω : ℝ}
    {m0 : ℕ} (U : SignHolographicUniverse L d N)
    (hc : 0 < c) (hR : 0 < R) (hN : 0 < N)
    (hcut : ∀ i : Fin N,
      compactFrequencyLadder R c m0 N i ≤ Ω) :
    L ^ d ≤ 2 ^ (compactDepthBound R c Ω) := by
  have hdepth : N ≤ compactDepthBound R c Ω :=
    compact_ladder_depth_le_bound hc hR hN hcut
  have hcard : L ^ d ≤ 2 ^ N := U.card_bound
  have hpow : 2 ^ N ≤ 2 ^ (compactDepthBound R c Ω) :=
    Nat.pow_le_pow_right (by norm_num) hdepth
  exact le_trans hcard hpow

/-- 若层数超过 compactDepthBound，则不存在符合截止的紧致频率梯。 -/
theorem no_compact_ladder_above_bound {R c Ω : ℝ} {m0 N : ℕ}
    (hc : 0 < c) (hR : 0 < R) (hN : 0 < N)
    (habove : compactDepthBound R c Ω < N)
    (hcut : ∀ i : Fin N,
      compactFrequencyLadder R c m0 N i ≤ Ω) : False := by
  have hle := compact_ladder_depth_le_bound hc hR hN hcut
  omega

/-- 若层数超过 compactDepthBound，则相应符号全息宇宙不存在。 -/
theorem no_signUniverse_above_bound {L d N : ℕ} {R c Ω : ℝ}
    {m0 : ℕ} (_U : SignHolographicUniverse L d N)
    (hc : 0 < c) (hR : 0 < R) (hN : 0 < N)
    (habove : compactDepthBound R c Ω < N)
    (hcut : ∀ i : Fin N,
      compactFrequencyLadder R c m0 N i ≤ Ω) : False := by
  have hdepth : N ≤ compactDepthBound R c Ω :=
    compact_ladder_depth_le_bound hc hR hN hcut
  omega

/-- 具体：R=1,c=1,Ω=9/2 时层数上界是 10。 -/
theorem compactDepthBound_example :
    compactDepthBound 1 1 ((9 : ℝ) / 2) = 10 := by
  unfold compactDepthBound
  norm_num

/-- 具体：该参数下任何符号全息宇宙满足 L^d≤2^10=1024。 -/
theorem universe_card_le_1024_example {L d N : ℕ}
    (U : SignHolographicUniverse L d N)
    (hN : 0 < N)
    (hcut : ∀ i : Fin N,
      compactFrequencyLadder 1 1 0 N i ≤ (9 : ℝ) / 2) :
    L ^ d ≤ 2 ^ 10 := by
  have h := universe_card_le_compactDepthBound U
    (by norm_num) (by norm_num) hN hcut
  simpa [compactDepthBound_example] using h

/-- 边界：本模块不证明 Ω 的物理来源，也不证明自然实现全息。 -/
def EmpiricalCutoffOmegaSourceExists : Prop := False

theorem empirical_cutoff_omega_source_not_asserted :
    ¬ EmpiricalCutoffOmegaSourceExists := by
  intro h
  exact h

end ProjectionPhysics.PESHolographicCutoffCapacity
