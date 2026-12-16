-- ProjectionPhysics — PESHolographicEnergySum：总能量预算的二次层数界
--
-- 上一轮只用了“单项 ≤ 总预算”。本轮显式计算 N 层紧致模的总能量：
--   ladderEnergy_i = (ħc/(2R)) * (m0 + i)
--   ∑_{i=0}^{N-1} ladderEnergy_i
--     = (ħc/(2R)) * (N·m0 + N(N-1)/2).
-- 因为 m0≥0，得到更强必要条件：
--   (ħc/(2R)) * (N(N-1)/2) ≤ E_tot.
--
-- 具体：预算 4、R=c=ħ=1 时，5 层已需 5>4，因此不存在 5 层能量预算梯。
-- 边界：仍不证明自然存在有限总能量预算或真实全息实现。

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

import ProjectionPhysics.Explorations.PESHolographicEnergyBudget

namespace ProjectionPhysics.PESHolographicEnergySum

open ProjectionPhysics
open ProjectionPhysics.CompactHiddenFiberMode
open ProjectionPhysics.PESHolographicSignSource
open ProjectionPhysics.PESHolographicCompactSlots
open ProjectionPhysics.PESHolographicDepth
open ProjectionPhysics.PESHolographicCutoffCapacity
open ProjectionPhysics.PESHolographicEnergyCutoff
open ProjectionPhysics.PESHolographicEnergyBudget

/-- Fin N 上自然数索引的实数和：
    ∑_{i=0}^{N-1} i = N(N−1)/2。 -/
theorem sum_fin_val_real (N : ℕ) :
    (∑ i : Fin N, (i.val : ℝ)) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  induction N with
  | zero =>
      simp
  | succ n ih =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.cast_zero, zero_add, Fin.val_succ]
      simp_rw [Nat.cast_add, Nat.cast_one]
      rw [Finset.sum_add_distrib, ih]
      simp
      ring

/-- ∑_{i=0}^{N-1} (m0+i) 的闭式。 -/
theorem sum_fin_add_val_real (m0 N : ℕ) :
    (∑ i : Fin N, ((m0 + i.val : ℕ) : ℝ)) =
      (N : ℝ) * (m0 : ℝ) + (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  have hterm : ∀ i : Fin N,
      ((m0 + i.val : ℕ) : ℝ) = (m0 : ℝ) + (i.val : ℝ) := by
    intro i
    push_cast
    rfl
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  rw [Finset.sum_add_distrib]
  rw [sum_fin_val_real N]
  simp

/-- 紧致频率梯第 i 层能量闭式：
    ladderEnergy_i = (ħc/(2R))·(m0+i)。 -/
theorem ladderEnergy_eq (hbar R c : ℝ) (m0 N : ℕ) (hR : R ≠ 0)
    (i : Fin N) :
    ladderEnergy hbar R c m0 N i =
      (hbar * c / (2 * R)) * ((m0 + i.val : ℕ) : ℝ) := by
  unfold ladderEnergy modeEnergy compactFrequencyLadder compactModeFrequency modeWavenumber
  have hcast : ((((m0 + i.val : ℕ) : ℤ) : ℝ)) =
      ((m0 + i.val : ℕ) : ℝ) := by norm_cast
  rw [hcast]
  field_simp [hR]

/-- N 层紧致频率梯能量总和的闭式。 -/
theorem sum_ladderEnergy_eq (hbar R c : ℝ) (m0 N : ℕ) (hR : R ≠ 0) :
    (∑ i : Fin N, ladderEnergy hbar R c m0 N i) =
      (hbar * c / (2 * R)) *
        ((N : ℝ) * (m0 : ℝ) +
          (N : ℝ) * ((N : ℝ) - 1) / 2) := by
  rw [Finset.sum_congr rfl
    (fun i _ => ladderEnergy_eq hbar R c m0 N hR i)]
  rw [← Finset.mul_sum]
  rw [sum_fin_add_val_real m0 N]

/-- 总能量预算给出的二次层数必要条件：
    (ħc/(2R))·(N(N−1)/2) ≤ E_tot。 -/
theorem energyBudget_quadratic_bound {hbar R c : ℝ} {m0 N : ℕ}
    {E_tot : ℝ} (hc : 0 < c) (hR : 0 < R)
    (H : EnergyBudget hbar R c m0 N E_tot) :
    (hbar * c / (2 * R)) *
      ((N : ℝ) * ((N : ℝ) - 1) / 2) ≤ E_tot := by
  have hRne : R ≠ 0 := ne_of_gt hR
  have hsum := sum_ladderEnergy_eq hbar R c m0 N hRne
  have hbudget :
      (hbar * c / (2 * R)) *
        ((N : ℝ) * (m0 : ℝ) +
          (N : ℝ) * ((N : ℝ) - 1) / 2) ≤ E_tot := by
    rw [← hsum]
    exact H.sum_le
  have hhbar : 0 < hbar := H.hbar_pos
  have hfactor_nonneg : 0 ≤ hbar * c / (2 * R) := by positivity
  have hm0_nonneg : 0 ≤ (N : ℝ) * (m0 : ℝ) := by positivity
  have hlower :
      (hbar * c / (2 * R)) *
        ((N : ℝ) * ((N : ℝ) - 1) / 2) ≤
      (hbar * c / (2 * R)) *
        ((N : ℝ) * (m0 : ℝ) +
          (N : ℝ) * ((N : ℝ) - 1) / 2) := by
    apply mul_le_mul_of_nonneg_left _ hfactor_nonneg
    nlinarith [hm0_nonneg]
  exact le_trans hlower hbudget

/-- 若二次项本身超过总预算，则不存在相应能量预算。 -/
theorem no_energyBudget_of_quadratic_term_gt {hbar R c : ℝ} {m0 N : ℕ}
    {E_tot : ℝ} (hc : 0 < c) (hR : 0 < R)
    (hsmall : E_tot <
      (hbar * c / (2 * R)) *
        ((N : ℝ) * ((N : ℝ) - 1) / 2))
    (H : EnergyBudget hbar R c m0 N E_tot) : False := by
  have hle := energyBudget_quadratic_bound hc hR H
  linarith

/-- 具体：R=c=ħ=1、预算 4 时，任何 5 层紧致频率梯都超预算。 -/
theorem no_energyBudget4_for_five_layers {N : ℕ}
    (hN5 : 5 ≤ N)
    (H : EnergyBudget 1 1 1 0 N 4) : False := by
  have hNreal : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN5
  have hN1 : (4 : ℝ) ≤ (N : ℝ) - 1 := by linarith
  have hprod : (20 : ℝ) ≤ (N : ℝ) * ((N : ℝ) - 1) := by
    calc
      20 = (5 : ℝ) * 4 := by norm_num
      _ ≤ (N : ℝ) * ((N : ℝ) - 1) :=
        mul_le_mul hNreal hN1 (by norm_num) (by linarith)
  have hterm : (5 : ℝ) ≤
      ((1 * 1 / (2 * 1)) *
        ((N : ℝ) * ((N : ℝ) - 1) / 2)) := by
    nlinarith
  have hbound := energyBudget_quadratic_bound
    (hbar := 1) (R := 1) (c := 1) (m0 := 0) (N := N) (E_tot := 4)
    (by norm_num) (by norm_num) H
  norm_num at hbound
  linarith

/-- 边界：本模块不证明自然存在有限总能量预算或真实全息实现。 -/
def EmpiricalEnergySumBudgetExists : Prop := False

theorem empirical_energy_sum_budget_not_asserted :
    ¬ EmpiricalEnergySumBudgetExists := by
  intro h
  exact h

end ProjectionPhysics.PESHolographicEnergySum
