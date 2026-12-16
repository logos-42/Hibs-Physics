-- ProjectionPhysics — PESHolographicCompactSlots：紧致相位圆如何给出频率间隔
--
-- 上一轮证明：连续截止本身不定层数，必须有频率间隔律。
-- 本轮从已有紧致隐纤维模接口取出候选间隔律：
--   modeWavenumber R m = m/(2R)
--   相邻模频率差 Δω = c/(2R).
--
-- 对长度 N、起点 m0 的连续紧致频率梯，若所有频率不超过截止 Ω，则
--   (N-1)·c/(2R) ≤ Ω.
--
-- 这把 N 的容量截止转化为半径 R、传播速度 c、截止 Ω 的可检验关系，
-- 并给出具体判死：R=1,c=1,Ω=9/2 时 11 层不可能。
--
-- 不证明自然真的使用这条紧致模梯或 Ω 的来源。

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

import ProjectionPhysics.Explorations.CompactHiddenFiberMode
import ProjectionPhysics.Explorations.PESHolographicDepth
import ProjectionPhysics.Explorations.PESHolographicCutoff
import ProjectionPhysics.Explorations.PESHolographicSpacing

namespace ProjectionPhysics.PESHolographicCompactSlots

open ProjectionPhysics
open ProjectionPhysics.CompactHiddenFiberMode
open ProjectionPhysics.PESHolographicSignSource
open ProjectionPhysics.PESHolographicDepth
open ProjectionPhysics.PESHolographicCutoff
open ProjectionPhysics.PESHolographicSpacing

/-- 紧致圆上第 m 个非负模的频率（复用已有 modeWavenumber）。 -/
noncomputable def compactModeFrequency (R c : ℝ) (m : ℕ) : ℝ :=
  c * modeWavenumber R (m : ℤ)

/-- 相邻紧致模的频差恒为 c/(2R)。 -/
theorem compactModeFrequency_succ_sub (R c : ℝ) (hR : R ≠ 0) (m : ℕ) :
    compactModeFrequency R c (m + 1) - compactModeFrequency R c m =
      c / (2 * R) := by
  unfold compactModeFrequency modeWavenumber
  have hm1 : (((m + 1 : ℕ) : ℤ) : ℝ) = (m : ℝ) + 1 := by
    norm_cast
  have hm0 : (((m : ℕ) : ℤ) : ℝ) = (m : ℝ) := by
    norm_cast
  rw [hm1, hm0]
  field_simp [hR]
  ring

/-- 从 m0 开始连续取 N 个紧致模频率的梯。 -/
noncomputable def compactFrequencyLadder (R c : ℝ) (m0 N : ℕ)
    (i : Fin N) : ℝ :=
  compactModeFrequency R c (m0 + i.val)

/-- 紧致频率梯严格递增。 -/
theorem compactFrequencyLadder_strictMono (R c : ℝ) (hc : 0 < c)
    (hR : 0 < R) (m0 N : ℕ) :
    StrictMono (compactFrequencyLadder R c m0 N) := by
  intro i j hij
  unfold compactFrequencyLadder compactModeFrequency modeWavenumber
  have hRne : R ≠ 0 := ne_of_gt hR
  have hdenPos : 0 < 2 * R := by positivity
  have hnat : m0 + i.val < m0 + j.val := Nat.add_lt_add_left hij m0
  have hreal : (((m0 + i.val : ℕ) : ℤ) : ℝ) <
      (((m0 + j.val : ℕ) : ℤ) : ℝ) := by
    exact_mod_cast hnat
  have hquot : (((m0 + i.val : ℕ) : ℤ) : ℝ) / (2 * R) <
      (((m0 + j.val : ℕ) : ℤ) : ℝ) / (2 * R) :=
    div_lt_div_of_pos_right hreal hdenPos
  have hmul := mul_lt_mul_of_pos_left hquot hc
  simpa [hRne] using hmul

/-- N 层紧致频率梯若全在截止 Ω 内，则相邻间隔给出总跨度下界。 -/
theorem compactFrequencyLadder_gap_bound (R c Ω : ℝ) (m0 N : ℕ)
    (hc : 0 < c) (hR : 0 < R) (hN : 0 < N)
    (hcut : ∀ i : Fin N,
      compactFrequencyLadder R c m0 N i ≤ Ω) :
    ((N - 1 : ℕ) : ℝ) * (c / (2 * R)) ≤ Ω := by
  have hidx : N - 1 < N := by omega
  let last : Fin N := ⟨N - 1, hidx⟩
  have hlast := hcut last
  have htop : compactFrequencyLadder R c m0 N last =
      (((m0 + (N - 1) : ℕ) : ℝ)) * (c / (2 * R)) := by
    unfold compactFrequencyLadder compactModeFrequency modeWavenumber
    have hcast : (((m0 + (N - 1) : ℕ) : ℤ) : ℝ) =
        ((m0 + (N - 1) : ℕ) : ℝ) := by norm_cast
    rw [hcast]
    field_simp [ne_of_gt hR]
  have hbase : 0 ≤ ((m0 : ℕ) : ℝ) * (c / (2 * R)) := by positivity
  have hbase_le : (0 : ℝ) ≤
      ((m0 : ℕ) : ℝ) * (c / (2 * R)) := hbase
  rw [htop] at hlast
  have hsum : (((m0 + (N - 1) : ℕ) : ℝ)) =
      ((m0 : ℕ) : ℝ) + ((N - 1 : ℕ) : ℝ) := by norm_cast
  rw [hsum] at hlast
  have hsplit :
      (((m0 : ℕ) : ℝ) + ((N - 1 : ℕ) : ℝ)) * (c / (2 * R)) =
        ((m0 : ℕ) : ℝ) * (c / (2 * R)) +
          ((N - 1 : ℕ) : ℝ) * (c / (2 * R)) := by ring
  rw [hsplit] at hlast
  linarith

/-- 紧致梯与符号全息模型同时存在时，容量和截止同时受限。 -/
theorem compact_holographic_capacity_and_cutoff {L d N : ℕ} {R c Ω : ℝ}
    {m0 : ℕ} (U : SignHolographicUniverse L d N)
    (hc : 0 < c) (hR : 0 < R) (hN : 0 < N)
    (hcut : ∀ i : Fin N,
      compactFrequencyLadder R c m0 N i ≤ Ω) :
    SignDepthCaptures L d N ∧
      ((N - 1 : ℕ) : ℝ) * (c / (2 * R)) ≤ Ω := by
  constructor
  · exact U.card_bound
  · exact compactFrequencyLadder_gap_bound R c Ω m0 N hc hR hN hcut

/-- 具体判死：R=1,c=1,Ω=9/2 时，任何 11 层紧致频率梯都放不下。 -/
theorem no_11_level_compact_ladder_under_cutoff_9_2
    (hcut : ∀ i : Fin 11,
      compactFrequencyLadder 1 1 0 11 i ≤ (9 : ℝ) / 2) : False := by
  have h := compactFrequencyLadder_gap_bound 1 1 ((9 : ℝ) / 2) 0 11
    (by norm_num) (by norm_num) (by norm_num) hcut
  norm_num at h

/-- 边界：本模块不证明自然使用紧致频率梯、截止 Ω 或全息实现。 -/
def EmpiricalCompactSlotLadderExists : Prop := False

theorem empirical_compact_slot_ladder_not_asserted :
    ¬ EmpiricalCompactSlotLadderExists := by
  intro h
  exact h

end ProjectionPhysics.PESHolographicCompactSlots
