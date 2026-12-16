-- ProjectionPhysics — PESHolographicEnergyBudget：总能量预算如何给 E_max
--
-- 上一轮证明紧致圆本身不给最大能量；本轮测试额外有限总能量预算：
--   若 N 个模式能量非负，且当前总能量预算为 E_tot，
--   则每个模式能量 ≤ 总预算（有限非负和的单项不超过总和）。
-- 于是上一轮能量截止容量界可代入 E_max=E_tot：
--   L^d ≤ 2^(floor(2R E_tot/(ħc))+1).
--
-- 具体：预算 E_tot=4, R=c=ħ=1 时容量≤512，10^3 格宇宙不可能。
-- 不证明自然存在总能量预算或任何动力学。

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

import ProjectionPhysics.Explorations.PESHolographicEnergyCutoff

namespace ProjectionPhysics.PESHolographicEnergyBudget

open ProjectionPhysics
open ProjectionPhysics.CompactHiddenFiberMode
open ProjectionPhysics.PESHolographicSignSource
open ProjectionPhysics.PESHolographicCompactSlots
open ProjectionPhysics.PESHolographicDepth
open ProjectionPhysics.PESHolographicCutoffCapacity
open ProjectionPhysics.PESHolographicEnergyCutoff

/-- 紧致频率梯上第 i 层的模式能量。 -/
noncomputable def ladderEnergy (hbar R c : ℝ) (m0 N : ℕ)
    (i : Fin N) : ℝ :=
  modeEnergy hbar (compactFrequencyLadder R c m0 N i)

/-- 紧致频率梯模式能量非负。 -/
theorem ladderEnergy_nonneg {hbar R c : ℝ} {m0 N : ℕ}
    (hhbar : 0 < hbar) (hc : 0 < c) (hR : 0 < R) (i : Fin N) :
    0 ≤ ladderEnergy hbar R c m0 N i := by
  unfold ladderEnergy modeEnergy compactFrequencyLadder compactModeFrequency modeWavenumber
  have hnum : 0 ≤ (((m0 + i.val : ℕ) : ℤ) : ℝ) := by positivity
  have hden : 0 < 2 * R := by positivity
  have hquot : 0 ≤ ((((m0 + i.val : ℕ) : ℤ) : ℝ) / (2 * R)) :=
    div_nonneg hnum (le_of_lt hden)
  exact mul_nonneg (le_of_lt hhbar) (mul_nonneg (le_of_lt hc) hquot)

/-- 有限总能量预算模型：所有模式能量非负，总和不超过 E_tot。 -/
structure EnergyBudget (hbar R c : ℝ) (m0 N : ℕ) (E_tot : ℝ) where
  hbar_pos : 0 < hbar
  total_pos : 0 < E_tot
  sum_le : (∑ i : Fin N, ladderEnergy hbar R c m0 N i) ≤ E_tot

/-- 非负总预算下，每个模式能量不超过总预算。 -/
theorem EnergyBudget.mode_le {hbar R c : ℝ} {m0 N : ℕ} {E_tot : ℝ}
    (H : EnergyBudget hbar R c m0 N E_tot)
    (hc : 0 < c) (hR : 0 < R) (i : Fin N) :
    ladderEnergy hbar R c m0 N i ≤ E_tot := by
  have hn : ∀ j : Fin N, 0 ≤ ladderEnergy hbar R c m0 N j :=
    fun j => ladderEnergy_nonneg H.hbar_pos hc hR j
  have hsingle : ladderEnergy hbar R c m0 N i ≤
      ∑ j : Fin N, ladderEnergy hbar R c m0 N j :=
    Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)
  exact le_trans hsingle H.sum_le

/-- 总能量预算 E_tot 下的全息容量界。 -/
theorem universe_card_le_energyBudget_bound {L d N : ℕ}
    {R c hbar E_tot : ℝ} {m0 : ℕ}
    (U : SignHolographicUniverse L d N)
    (hc : 0 < c) (hR : 0 < R) (hN : 0 < N)
    (H : EnergyBudget hbar R c m0 N E_tot) :
    L ^ d ≤
      2 ^ (compactDepthBound R c (E_tot / hbar)) := by
  have hcutE : ∀ i : Fin N,
      modeEnergy hbar
        (compactFrequencyLadder R c m0 N i) ≤ E_tot := by
    intro i
    exact H.mode_le hc hR i
  have Hcap : EnergyCap hbar E_tot := ⟨H.hbar_pos, H.total_pos⟩
  exact universe_card_le_energy_cap_bound U hc hR Hcap hN hcutE

/-- 若预算 E_tot 诱导的层数界低于 N_min，则不存在该预算下的符号全息模型。 -/
theorem no_energyBudget_universe_of_depthBound_lt_min
    {L d N : ℕ} {R c hbar E_tot : ℝ} {m0 : ℕ}
    (U : SignHolographicUniverse L d N)
    (hc : 0 < c) (hR : 0 < R) (hN : 0 < N)
    (H : EnergyBudget hbar R c m0 N E_tot)
    (habove : compactDepthBound R c (E_tot / hbar) <
      minSignDepth L d) : False := by
  have hcap := universe_card_le_energyBudget_bound
    U hc hR hN H
  have hcapture : SignDepthCaptures L d
      (compactDepthBound R c (E_tot / hbar)) := hcap
  exact (signDepthCaptures_false_of_lt_minSignDepth habove) hcapture

/-- 具体判死：总能量预算 4、R=c=ħ=1 时不存在 \(10^3\) 格宇宙的紧致符号全息模型。 -/
theorem no_energyBudget_4_for_1000_universe {N : ℕ}
    (U : SignHolographicUniverse 10 3 N) (hN : 0 < N)
    (H : EnergyBudget 1 1 1 0 N 4) : False := by
  have hcutE : ∀ i : Fin N,
      modeEnergy 1 (compactFrequencyLadder 1 1 0 N i) ≤ 4 := by
    intro i
    exact H.mode_le (R := 1) (c := 1) (m0 := 0) (by norm_num) (by norm_num) i
  exact no_energyEx4_for_1000_universe U hN hcutE

/-- 边界：本模块不声明自然存在有限总能量预算。 -/
def EmpiricalTotalEnergyBudgetExists : Prop := False

theorem empirical_total_energy_budget_not_asserted :
    ¬ EmpiricalTotalEnergyBudgetExists := by
  intro h
  exact h

end ProjectionPhysics.PESHolographicEnergyBudget
