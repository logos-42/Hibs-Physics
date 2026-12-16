-- ProjectionPhysics — PESHolographicEnergyCutoff：把截止 Ω 接到能量上限 E_max
--
-- 上一轮得到紧致截止容量界：
--   L^d ≤ 2^(floor(2RΩ/c)+1).
-- 本轮把截止 Ω 接到能量上限：
--   模式能量 E = ħω (对应 QFTFlow.GQR3b 螺旋能量关系),
--   ħω ≤ E_max  ⟺  ω ≤ E_max/ħ.
-- 因此取 Ω = E_max/ħ，得到：
--   L^d ≤ 2^(floor(2R·E_max/(ħ·c))+1).
--
-- 判死：若能量上限给出的层数上界低于信号全息容量深度，则不存在
-- 满足能量上限的紧致符号全息模型。具体 R=c=ħ=1, E_max=4 时
-- 层数上界为 9，容量上界 512<1000，10^3 格宇宙不可能。
--
-- 不证明真实最大能量 E_max 的来源；只把 Ω 缺口推进为 E_max 缺口。

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

import ProjectionPhysics.Explorations.PESHolographicCutoffCapacity
import ProjectionPhysics.Explorations.PESHolographicDepth

namespace ProjectionPhysics.PESHolographicEnergyCutoff

open ProjectionPhysics
open ProjectionPhysics.PESHolographicSignSource
open ProjectionPhysics.PESHolographicDepth
open ProjectionPhysics.PESHolographicCompactSlots
open ProjectionPhysics.PESHolographicCutoffCapacity

/-- 能量—频率关系模型：模式能量 E=ħω。 -/
def modeEnergy (hbar omega : ℝ) : ℝ :=
  hbar * omega

/-- 正 ħ>0 时，能量不超过 E_max 等价于频率不超过 E_max/ħ。 -/
theorem modeEnergy_le_iff_freq_le_div {hbar E_max omega : ℝ}
    (hhbar : 0 < hbar) :
    modeEnergy hbar omega ≤ E_max ↔ omega ≤ E_max / hbar := by
  unfold modeEnergy
  constructor
  · intro h
    rw [le_div_iff₀ hhbar]
    rwa [mul_comm]
  · intro h
    have h' : omega * hbar ≤ E_max := (le_div_iff₀ hhbar).mp h
    rwa [mul_comm] at h'

/-- 能量上限模型数据：正 ħ 与正最大能量。 -/
structure EnergyCap (hbar E_max : ℝ) where
  hbar_pos : 0 < hbar
  emax_pos : 0 < E_max

/-- 能量上限 E_max 下的闭式层数界与全息容量界。 -/
theorem universe_card_le_energy_cap_bound {L d N : ℕ}
    {R c hbar E_max : ℝ} {m0 : ℕ}
    (U : SignHolographicUniverse L d N)
    (hc : 0 < c) (hR : 0 < R) (H : EnergyCap hbar E_max)
    (hN : 0 < N)
    (hcutE : ∀ i : Fin N,
      modeEnergy hbar
        (compactFrequencyLadder R c m0 N i) ≤ E_max) :
    L ^ d ≤
      2 ^ (compactDepthBound R c (E_max / hbar)) := by
  have hcutFreq : ∀ i : Fin N,
      compactFrequencyLadder R c m0 N i ≤ E_max / hbar := by
    intro i
    exact (modeEnergy_le_iff_freq_le_div H.hbar_pos).mp (hcutE i)
  exact universe_card_le_compactDepthBound U hc hR hN hcutFreq

/-- 若能量上限诱导的层数界低于最小容量深度，则不存在符号全息模型。 -/
theorem no_energyCap_universe_of_depthBound_lt_min
    {L d N : ℕ} {R c hbar E_max : ℝ} {m0 : ℕ}
    (U : SignHolographicUniverse L d N)
    (hc : 0 < c) (hR : 0 < R) (H : EnergyCap hbar E_max)
    (hN : 0 < N)
    (hcutE : ∀ i : Fin N,
      modeEnergy hbar
        (compactFrequencyLadder R c m0 N i) ≤ E_max)
    (habove : compactDepthBound R c (E_max / hbar) <
      minSignDepth L d) : False := by
  have hcap := universe_card_le_energy_cap_bound
    U hc hR H hN hcutE
  have hcapture : SignDepthCaptures L d
      (compactDepthBound R c (E_max / hbar)) := hcap
  have hnot :=
    signDepthCaptures_false_of_lt_minSignDepth habove
  exact hnot hcapture

/-- 具体：R=c=ħ=1, E_max=4 时，层数上界是 9。 -/
theorem compactDepthBound_energyEx4 :
    compactDepthBound 1 1 ((4 : ℝ) / 1) = 9 := by
  unfold compactDepthBound
  norm_num

/-- 具体判死：R=c=ħ=1, E_max=4 时不存在 10^3 格宇宙的紧致符号全息模型。 -/
theorem no_energyEx4_for_1000_universe {N : ℕ}
    (U : SignHolographicUniverse 10 3 N)
    (hN : 0 < N)
    (hcutE : ∀ i : Fin N,
      modeEnergy 1 (compactFrequencyLadder 1 1 0 N i) ≤ 4) :
    False := by
  have H : EnergyCap 1 4 := ⟨by norm_num, by norm_num⟩
  have h := universe_card_le_energy_cap_bound
    (R := 1) (c := 1) (hbar := 1) (E_max := 4) (m0 := 0)
    U (by norm_num) (by norm_num) H hN hcutE
  have hb : compactDepthBound 1 1 ((4 : ℝ) / 1) = 9 :=
    compactDepthBound_energyEx4
  rw [hb] at h
  norm_num at h

/-- 边界：本模块不证明真实最大能量 E_max 的来源，也不证明自然全息。 -/
def EmpiricalEnergyCapSourceExists : Prop := False

theorem empirical_energy_cap_source_not_asserted :
    ¬ EmpiricalEnergyCapSourceExists := by
  intro h
  exact h

end ProjectionPhysics.PESHolographicEnergyCutoff
