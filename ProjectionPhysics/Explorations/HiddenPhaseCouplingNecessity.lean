-- ProjectionPhysics — HiddenPhaseCouplingNecessity：相位敏感功率的必要耦合条件
--
-- 本模块只做当前定义层的结构推理，不新增物理公设。
-- 结论边界：在当前相位盲通道集合下，若某个功率读出对纯隐相位平移敏感，
-- 那么它必须要求新增 hiddenPhase → C 流或 hiddenPhase → μ 的耦合输入；
-- 这不是在宣称真实装置存在，也不是证明宇宙中不存在其他耦合机制。
--
-- `HiddenPhaseToCFlowProvided` / `HiddenPhaseToMuProvided` 仍沿用
-- `HiddenPhaseCouplingNoGo` 的 False 账本：本批未允许新增这两类耦合输入。

import Mathlib.Basic.Real.Basic
import ProjectionPhysics.Explorations.FlowStateSpace
import ProjectionPhysics.Explorations.HiddenPhaseTransducerNoGo
import ProjectionPhysics.Explorations.HiddenPhasePowerNoGo
import ProjectionPhysics.Explorations.HiddenPhaseCouplingNoGo

namespace ProjectionPhysics.HiddenPhaseCouplingNecessity

open ProjectionPhysics
open ProjectionPhysics.FlowStateSpace
open ProjectionPhysics.HiddenPhaseTransducerNoGo
open ProjectionPhysics.HiddenPhasePowerNoGo
open ProjectionPhysics.HiddenPhaseCouplingNoGo

/-! ### HPCN1. 相位敏感读出 -/

/-- 相位敏感：存在某个纯隐相位平移使读出值改变。 -/
def phaseSensitive (R : FlowState → ℝ) : Prop :=
  ∃ s φ, R (shiftPhase s φ) ≠ R s

/-! ### HPCN2. 相位敏感与无耦合可提取互斥 -/

/-- 相位敏感读出不能是无耦合可提取读出。 -/
theorem phaseSensitive_not_couplingFree (R : FlowState → ℝ) :
    phaseSensitive R → ¬ CouplingFreeExtraction R := by
  intro hphase hfree
  rcases hphase with ⟨s, φ, hneq⟩
  exact hneq (hfree.phaseBlind s φ)

/-- 无耦合可提取读出不能是相位敏感读出。 -/
theorem couplingFree_not_phaseSensitive (R : FlowState → ℝ) :
    CouplingFreeExtraction R → ¬ phaseSensitive R := by
  intro hfree hphase
  exact (phaseSensitive_not_couplingFree R hphase) hfree

/-! ### HPCN3. 相位敏感功率的必要耦合条件 -/

/-- 当前账本下，若结构功率读出相位敏感，则必须提供至少一类隐相位耦合输入。 -/
theorem phaseSensitivePower_requires_hiddenCoupling
    (flux targetCount energyPerEvent efficiency : ℝ)
    (σ : PhaseBlindReadout ℝ)
    (hphase :
      phaseSensitive
        ((extractablePowerReadout flux targetCount energyPerEvent efficiency σ).read)) :
    HiddenPhaseToCFlowProvided ∨ HiddenPhaseToMuProvided := by
  by_contra hno
  have hno' : ¬ HiddenPhaseToCFlowProvided ∧ ¬ HiddenPhaseToMuProvided := not_or.mp hno
  have hfree :
      CouplingFreeExtraction
        ((extractablePowerReadout flux targetCount energyPerEvent efficiency σ).read) :=
    extractablePowerReadout_couplingFree
      flux targetCount energyPerEvent efficiency σ hno'.1 hno'.2
  exact (couplingFree_not_phaseSensitive _ hfree) hphase

/-! ### HPCN4. phaseProbe 见证点上的必要条件 -/

/-- 若结构功率读出在 phaseProbe 的纯相位平移上已经敏感，同样要求新增耦合输入。 -/
theorem phaseSensitivePowerAtPhaseProbe_requires_hiddenCoupling
    (flux targetCount energyPerEvent efficiency : ℝ)
    (σ : PhaseBlindReadout ℝ)
    (hphase :
      ∃ φ,
        (extractablePowerReadout flux targetCount energyPerEvent efficiency σ).read
            (shiftPhase phaseProbe φ) ≠
          (extractablePowerReadout flux targetCount energyPerEvent efficiency σ).read
            phaseProbe) :
    HiddenPhaseToCFlowProvided ∨ HiddenPhaseToMuProvided := by
  rcases hphase with ⟨φ, hneq⟩
  exact phaseSensitivePower_requires_hiddenCoupling
    flux targetCount energyPerEvent efficiency σ
    ⟨phaseProbe, φ, hneq⟩

end ProjectionPhysics.HiddenPhaseCouplingNecessity
