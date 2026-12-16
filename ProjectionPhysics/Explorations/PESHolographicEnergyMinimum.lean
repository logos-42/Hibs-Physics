-- ProjectionPhysics — PESHolographicEnergyMinimum：消去 N 的最小总能量预算
--
-- 上一轮得到多模总和预算的二次必要条件：
--   quadraticEnergyBound(hbar,R,c,N) ≤ E_tot,
--   其中 quadraticEnergyBound = (ħc/(2R))·(N(N−1)/2).
-- 另一方面，符号全息编码给 L^d≤2^N，故 N≥N_min(L,d)。
-- 因 N(N−1) 对 N 单调，任何符号全息模型的预算都必须至少为：
--   holographicMinimumEnergyBudget = quadraticEnergyBound(N_min(L,d)).
--
-- 这把未知 N 消去：
--   E_tot ≥ (ħc/(2R))·(N_min(N_min−1)/2).
-- 具体：L=10,d=3 时 N_min=10，故 E_tot≥45/2 (R=c=ħ=1)。
--
-- 不证明自然存在有限总能量预算或真实全息实现。

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

import ProjectionPhysics.Explorations.PESHolographicEnergySum

namespace ProjectionPhysics.PESHolographicEnergyMinimum

open ProjectionPhysics
open ProjectionPhysics.PESHolographicSignSource
open ProjectionPhysics.PESHolographicDepth
open ProjectionPhysics.PESHolographicCutoff
open ProjectionPhysics.PESHolographicCompactSlots
open ProjectionPhysics.PESHolographicCutoffCapacity
open ProjectionPhysics.PESHolographicEnergyCutoff
open ProjectionPhysics.PESHolographicEnergyBudget
open ProjectionPhysics.PESHolographicEnergySum

/-- 二次能量成本项：
    quadraticEnergyBound(hbar,R,c,N) = (ħc/(2R))·(N(N−1)/2)。 -/
noncomputable def quadraticEnergyBound (hbar R c : ℝ) (N : ℕ) : ℝ :=
  (hbar * c / (2 * R)) * ((N : ℝ) * ((N : ℝ) - 1) / 2)

/-- Nat 乘积 M(M−1) 对 M 单调。 -/
lemma nat_quad_mono {M N : ℕ} (hMN : M ≤ N) :
    M * (M - 1) ≤ N * (N - 1) := by
  have hsub : M - 1 ≤ N - 1 := by omega
  exact Nat.mul_le_mul hMN hsub

/-- Nat 乘积的实数cast等于实数乘积 N(N−1)。 -/
lemma nat_quad_cast (N : ℕ) :
    ((N * (N - 1) : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
  by_cases hN : N = 0
  · subst N
    norm_num
  · have h1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
    rw [Nat.cast_mul, Nat.cast_sub h1]
    norm_num

/-- 实数二次项 N(N−1) 对 N 单调。 -/
lemma real_quad_mono {M N : ℕ} (hMN : M ≤ N) :
    (M : ℝ) * ((M : ℝ) - 1) ≤
      (N : ℝ) * ((N : ℝ) - 1) := by
  have hnat := nat_quad_mono hMN
  have hcast : ((M * (M - 1) : ℕ) : ℝ) ≤
      ((N * (N - 1) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  simpa [nat_quad_cast M, nat_quad_cast N] using hcast

/-- 二次能量成本项随层数 N 单调。 -/
theorem quadraticEnergyBound_mono {hbar R c : ℝ} (hc : 0 < c) (hR : 0 < R)
    (hhbar : 0 < hbar) {M N : ℕ} (hMN : M ≤ N) :
    quadraticEnergyBound hbar R c M ≤
      quadraticEnergyBound hbar R c N := by
  unfold quadraticEnergyBound
  have hfac : 0 ≤ hbar * c / (2 * R) := by positivity
  have hq := real_quad_mono hMN
  have hqdiv :
      (M : ℝ) * ((M : ℝ) - 1) / 2 ≤
        (N : ℝ) * ((N : ℝ) - 1) / 2 := by
    nlinarith
  exact mul_le_mul_of_nonneg_left hqdiv hfac

/-- 最小总能量预算：只依赖 L,d,R,c,ħ，不再含未知层数 N。 -/
noncomputable def holographicMinimumEnergyBudget
    (hbar R c : ℝ) (L d : ℕ) : ℝ :=
  quadraticEnergyBound hbar R c (minSignDepth L d)

/-- 任意符号型全息宇宙都必须满足最小能量预算下界。 -/
theorem energyBudget_ge_holographicMinimum
    {L d N : ℕ} {hbar R c : ℝ} {m0 : ℕ} {E_tot : ℝ}
    (U : SignHolographicUniverse L d N)
    (hc : 0 < c) (hR : 0 < R)
    (H : EnergyBudget hbar R c m0 N E_tot) :
    holographicMinimumEnergyBudget hbar R c L d ≤ E_tot := by
  have hN : minSignDepth L d ≤ N := by
    apply minSignDepth_minimal
    exact U.card_bound
  have hmono := quadraticEnergyBound_mono hc hR H.hbar_pos hN
  have hbudget := energyBudget_quadratic_bound hc hR H
  exact le_trans hmono hbudget

/-- 若总预算低于最小能量成本，则不存在符号型全息模型。 -/
theorem no_energyBudget_below_holographicMinimum
    {L d N : ℕ} {hbar R c : ℝ} {m0 : ℕ} {E_tot : ℝ}
    (U : SignHolographicUniverse L d N)
    (hc : 0 < c) (hR : 0 < R) (H : EnergyBudget hbar R c m0 N E_tot)
    (hsmall : E_tot < holographicMinimumEnergyBudget hbar R c L d) : False := by
  have hge := energyBudget_ge_holographicMinimum U hc hR H
  linarith

/-- 具体：10^3 格宇宙的最小符号容量深度是 10。 -/
theorem holographicMinimumEnergyBudget_10_3 :
    holographicMinimumEnergyBudget 1 1 1 10 3 = (45 : ℝ) / 2 := by
  unfold holographicMinimumEnergyBudget quadraticEnergyBound
  rw [minSignDepth_10_3_eq_10]
  norm_num

/-- 具体：任何编码 10^3 格宇宙的紧致符号全息模型都需要 E_tot≥45/2。 -/
theorem energyBudget_ge_45_2_for_1000_universe {N : ℕ} {E_tot : ℝ}
    (U : SignHolographicUniverse 10 3 N)
    (H : EnergyBudget 1 1 1 0 N E_tot) :
    (45 : ℝ) / 2 ≤ E_tot := by
  have h := energyBudget_ge_holographicMinimum
    (hbar := 1) (R := 1) (c := 1) (m0 := 0)
    U (by norm_num) (by norm_num) H
  rwa [holographicMinimumEnergyBudget_10_3] at h

/-- 具体判死：总预算严格低于 45/2 时，10^3 格宇宙的紧致符号全息模型不存在。 -/
theorem no_energyBudget_below_45_2_for_1000_universe {N : ℕ} {E_tot : ℝ}
    (U : SignHolographicUniverse 10 3 N)
    (H : EnergyBudget 1 1 1 0 N E_tot)
    (hsmall : E_tot < (45 : ℝ) / 2) : False := by
  have hge := energyBudget_ge_45_2_for_1000_universe U H
  linarith

/-- 边界：本模块不声明自然存在最小能量预算或真实全息实现。 -/
def EmpiricalMinimumHolographicEnergyExists : Prop := False

theorem empirical_minimum_holographic_energy_not_asserted :
    ¬ EmpiricalMinimumHolographicEnergyExists := by
  intro h
  exact h

end ProjectionPhysics.PESHolographicEnergyMinimum
