-- ProjectionPhysics — PESHolographicEnergyUnbounded：紧致圆不给能量上限
--
-- 上一轮把截止 Ω 接到能量上限 E_max，并把剩余缺口定位为 E_max 的来源。
-- 本轮先做一个干净 no-go：
--   紧致模频率 compactModeFrequency R c m = c·m/(2R) 对 m∈ℕ 无上界。
--   因此：
--     1. 对任意 B，存在 m 使 B<ω_m；
--     2. 对任意 E，存在 m 使 E< ħω_m；
--     3. 不存在统一能量上界 E_bound 使所有紧致模都满足 ħω≤E_bound。
--
-- 结论：紧致相位量子化只给频率间隔 c/(2R)，不给最大能量 E_max。
-- 要得到有限 E_max，必须额外给出能量预算、最大场强或动力学截止。
--
-- 本模块不证明任何额外预算存在，也不证明自然全息。

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

import ProjectionPhysics.Explorations.PESHolographicEnergyCutoff

namespace ProjectionPhysics.PESHolographicEnergyUnbounded

open ProjectionPhysics
open ProjectionPhysics.CompactHiddenFiberMode
open ProjectionPhysics.PESHolographicCompactSlots
open ProjectionPhysics.PESHolographicEnergyCutoff

/-- 紧致模频率对模数 m 无上界。 -/
theorem compactModeFrequency_unbounded (R c B : ℝ) (hc : 0 < c) (hR : 0 < R) :
    ∃ m : ℕ, B < compactModeFrequency R c m := by
  have hfactor : 0 < c / (2 * R) := by positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (max 0 ((2 * R * B) / c))
  refine ⟨m, ?_⟩
  have hm_gt : (2 * R * B) / c < (m : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hm
  have hmul := mul_lt_mul_of_pos_right hm_gt hfactor
  have hleft : ((2 * R * B) / c) * (c / (2 * R)) = B := by
    field_simp [ne_of_gt hc, ne_of_gt hR]
  have hright : ((m : ℝ)) * (c / (2 * R)) =
      compactModeFrequency R c m := by
    unfold compactModeFrequency modeWavenumber
    norm_cast
    field_simp [ne_of_gt hR]
  rw [hleft] at hmul
  rw [hright] at hmul
  exact hmul

/-- 紧致模能量 E=ħω 对模数 m 也无上界。 -/
theorem compactModeEnergy_unbounded (hbar R c E : ℝ)
    (hhbar : 0 < hbar) (hc : 0 < c) (hR : 0 < R) :
    ∃ m : ℕ, E < modeEnergy hbar (compactModeFrequency R c m) := by
  obtain ⟨m, hm⟩ :=
    compactModeFrequency_unbounded R c (E / hbar) hc hR
  refine ⟨m, ?_⟩
  have hmul := mul_lt_mul_of_pos_left hm hhbar
  have hleft : hbar * (E / hbar) = E := by
    field_simp [ne_of_gt hhbar]
  rw [hleft] at hmul
  simpa [modeEnergy] using hmul

/-- no-go：紧致相位圆上不存在统一有限能量上界。 -/
theorem no_uniform_compact_energy_bound (hbar R c : ℝ)
    (hhbar : 0 < hbar) (hc : 0 < c) (hR : 0 < R) :
    ¬ ∃ E_bound : ℝ,
      ∀ m : ℕ,
        modeEnergy hbar (compactModeFrequency R c m) ≤ E_bound := by
  rintro ⟨E_bound, hbound⟩
  obtain ⟨m, hm⟩ :=
    compactModeEnergy_unbounded hbar R c E_bound hhbar hc hR
  exact (not_lt_of_ge (hbound m)) hm

/-- 推论：若容量界需要有限 E_max，则 E_max 不能由紧致量子化单独推出。 -/
theorem finite_energy_cutoff_requires_extra_input (hbar R c : ℝ)
    (hhbar : 0 < hbar) (hc : 0 < c) (hR : 0 < R) :
    ¬ (∃ E_max : ℝ,
      ∀ m : ℕ,
        modeEnergy hbar (compactModeFrequency R c m) ≤ E_max) :=
  no_uniform_compact_energy_bound hbar R c hhbar hc hR

/-- 边界：本模块不构造任何能量预算或最大场强。 -/
def EmpiricalEnergyBudgetExists : Prop := False

theorem empirical_energy_budget_not_asserted :
    ¬ EmpiricalEnergyBudgetExists := by
  intro h
  exact h

end ProjectionPhysics.PESHolographicEnergyUnbounded
