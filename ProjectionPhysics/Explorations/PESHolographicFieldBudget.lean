-- ProjectionPhysics — PESHolographicFieldBudget：有限场源对全息预算的硬顶
--
-- 上一轮得到不依赖层数 N 的最小预算：
--   E_min(L,d,R,c,ħ) = holographicMinimumEnergyBudget.
-- 本轮把总预算接到有限场源上限：
--   场源有 M 个离散细胞，每细胞能量 ≤ u_max，
--   则总供给 ≤ M·u_max。
-- 因此任何由该场源支撑的符号全息编码必须满足：
--   E_min(L,d,R,c,ħ) ≤ M·u_max.
-- 若 M·u_max < E_min，则模型判死。
--
-- 不证明自然存在该场源、细胞分解或能量密度上限。

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

import ProjectionPhysics.Explorations.PESHolographicEnergyMinimum

namespace ProjectionPhysics.PESHolographicFieldBudget

open ProjectionPhysics
open ProjectionPhysics.CompactHiddenFiberMode
open ProjectionPhysics.PESHolographicSignSource
open ProjectionPhysics.PESHolographicCompactSlots
open ProjectionPhysics.PESHolographicDepth
open ProjectionPhysics.PESHolographicCutoff
open ProjectionPhysics.PESHolographicCutoffCapacity
open ProjectionPhysics.PESHolographicEnergyCutoff
open ProjectionPhysics.PESHolographicEnergyBudget
open ProjectionPhysics.PESHolographicEnergySum
open ProjectionPhysics.PESHolographicEnergyMinimum

/-- 有限场源模型：每个细胞有非负能量且不超过 u_max。 -/
structure DiscreteFieldSource (M : ℕ) (u_max : ℝ) where
  energy : Fin M → ℝ
  cells_pos : 0 < M
  u_max_pos : 0 < u_max
  cell_nonneg : ∀ i : Fin M, 0 ≤ energy i
  cell_le : ∀ i : Fin M, energy i ≤ u_max

/-- 离散场源的总供给不超过 M·u_max。 -/
theorem fieldSupply_le_cells_times_umax {M : ℕ} {u_max : ℝ}
    (S : DiscreteFieldSource M u_max) :
    (∑ i : Fin M, S.energy i : ℝ) ≤ (M : ℝ) * u_max := by
  calc
    (∑ i : Fin M, S.energy i : ℝ) ≤ ∑ i : Fin M, u_max := by
      apply Finset.sum_le_sum
      intro i hi
      exact S.cell_le i
    _ = (M : ℝ) * u_max := by
      simp

/-- 离散场源总供给为正。 -/
theorem fieldSupply_pos {M : ℕ} {u_max : ℝ}
    (S : DiscreteFieldSource M u_max) :
    0 < (M : ℝ) * u_max := by
  exact mul_pos (by exact_mod_cast S.cells_pos) S.u_max_pos

/-- 若场源支撑符号全息模型，则最小全息预算不超过场源供给上限 M·u_max。 -/
theorem holographicMinimum_le_fieldSupply {L d N M : ℕ}
    {hbar R c u_max : ℝ} {m0 : ℕ}
    (U : SignHolographicUniverse L d N)
    (hc : 0 < c) (hR : 0 < R) (hhbar : 0 < hbar)
    (S : DiscreteFieldSource M u_max)
    (hfit :
      (∑ i : Fin N, ladderEnergy hbar R c m0 N i) ≤
        (M : ℝ) * u_max) :
    holographicMinimumEnergyBudget hbar R c L d ≤
      (M : ℝ) * u_max := by
  let H : EnergyBudget hbar R c m0 N ((M : ℝ) * u_max) :=
    { hbar_pos := hhbar
      total_pos := fieldSupply_pos S
      sum_le := hfit }
  exact energyBudget_ge_holographicMinimum U hc hR H

/-- 场源供给低于最小预算时，任何符号全息模型都判死。 -/
theorem no_field_supported_holography_of_small_supply {L d N M : ℕ}
    {hbar R c u_max : ℝ} {m0 : ℕ}
    (U : SignHolographicUniverse L d N)
    (hc : 0 < c) (hR : 0 < R) (hhbar : 0 < hbar)
    (S : DiscreteFieldSource M u_max)
    (hfit :
      (∑ i : Fin N, ladderEnergy hbar R c m0 N i) ≤
        (M : ℝ) * u_max)
    (hsmall :
      (M : ℝ) * u_max <
        holographicMinimumEnergyBudget hbar R c L d) : False := by
  have hle := holographicMinimum_le_fieldSupply
    U hc hR hhbar S hfit
  linarith

/-- 具体：10^3 格宇宙的最小预算是 45/2；9 个细胞×2 单位供给只有 18，必死。 -/
theorem no_field_supply_18_for_1000_universe {N : ℕ}
    (U : SignHolographicUniverse 10 3 N)
    (S : DiscreteFieldSource 9 2)
    (hfit :
      (∑ i : Fin N, ladderEnergy 1 1 1 0 N i) ≤ (9 : ℝ) * 2) : False := by
  have hle := holographicMinimum_le_fieldSupply
    (hbar := 1) (R := 1) (c := 1) (m0 := 0)
    U (by norm_num) (by norm_num) (by norm_num) S hfit
  rw [holographicMinimumEnergyBudget_10_3] at hle
  norm_num at hle

/-- 边界：本模块不声明自然有离散场源、细胞上限或全息实现。 -/
def EmpiricalDiscreteFieldSourceExists : Prop := False

theorem empirical_discrete_field_source_not_asserted :
    ¬ EmpiricalDiscreteFieldSourceExists := by
  intro h
  exact h

end ProjectionPhysics.PESHolographicFieldBudget
