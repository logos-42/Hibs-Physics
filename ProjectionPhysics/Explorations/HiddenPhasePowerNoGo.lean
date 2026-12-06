-- ProjectionPhysics — HiddenPhasePowerNoGo：相位盲功率判死
--
-- 本模块只做结构判死：若功率公式中唯一可能依赖隐相位的入口是相位盲截面，
-- 则由该截面构造出的功率读出对纯隐相位平移不变，不能作为隐相位换能器。
-- 这里不新增物理公设，也不对真实能量提取装置作任何存在性断言。

import Mathlib.Basic.Real.Basic
import ProjectionPhysics.Explorations.FlowStateSpace
import ProjectionPhysics.Explorations.HiddenPhaseTransducerNoGo

namespace ProjectionPhysics.HiddenPhasePowerNoGo

open ProjectionPhysics
open ProjectionPhysics.FlowStateSpace
open ProjectionPhysics.HiddenPhaseTransducerNoGo

/-! ### HPP1. 提取功率的结构公式 -/

/-- 提取功率结构输入：五个实数量按结构公式相乘。 -/
structure ExtractionInputs where
  flux : ℝ
  targetCount : ℝ
  energyPerEvent : ℝ
  efficiency : ℝ
  crossSection : ℝ

/-- 可提取功率的结构公式。 -/
def extractablePower (x : ExtractionInputs) : ℝ :=
  x.efficiency * x.flux * x.targetCount * x.energyPerEvent * x.crossSection

/-- 截面为零，则结构公式给出零功率。 -/
theorem extractablePower_crossSection_zero (x : ExtractionInputs)
    (h : x.crossSection = 0) : extractablePower x = 0 := by
  simp [extractablePower, h]

/-- 效率为零，则结构公式给出零功率。 -/
theorem extractablePower_efficiency_zero (x : ExtractionInputs)
    (h : x.efficiency = 0) : extractablePower x = 0 := by
  simp [extractablePower, h]

/-- 通量为零，则结构公式给出零功率。 -/
theorem extractablePower_flux_zero (x : ExtractionInputs)
    (h : x.flux = 0) : extractablePower x = 0 := by
  simp [extractablePower, h]

/-- 靶数为零，则结构公式给出零功率。 -/
theorem extractablePower_targetCount_zero (x : ExtractionInputs)
    (h : x.targetCount = 0) : extractablePower x = 0 := by
  simp [extractablePower, h]

/-- 单事件能量为零，则结构公式给出零功率。 -/
theorem extractablePower_energyPerEvent_zero (x : ExtractionInputs)
    (h : x.energyPerEvent = 0) : extractablePower x = 0 := by
  simp [extractablePower, h]

/-! ### HPP2. 相位盲截面读出给出相位盲功率读出 -/

/-- 把任意相位盲截面读出代入结构公式，得到相位盲功率读出。 -/
def extractablePowerReadout
    (flux targetCount energyPerEvent efficiency : ℝ)
    (σ : PhaseBlindReadout ℝ) : PhaseBlindReadout ℝ where
  read s :=
    extractablePower
      { flux := flux
        targetCount := targetCount
        energyPerEvent := energyPerEvent
        efficiency := efficiency
        crossSection := σ.read s }
  blind s φ := by
    simp [extractablePower, σ.blind s φ]

/-- 相位盲功率读出不能做隐相位换能器。 -/
theorem extractablePowerReadout_not_transducer
    (flux targetCount energyPerEvent efficiency : ℝ)
    (σ : PhaseBlindReadout ℝ) :
    ¬ ∃ s φ,
      (extractablePowerReadout flux targetCount energyPerEvent efficiency σ).read
          (shiftPhase s φ) ≠
        (extractablePowerReadout flux targetCount energyPerEvent efficiency σ).read s :=
  phase_blind_not_transducer
    (extractablePowerReadout flux targetCount energyPerEvent efficiency σ)

/-! ### HPP3. phaseProbe 上的结构判死 -/

/-- 在 phaseProbe 的纯相位平移上，若截面读出相位盲，则功率相等。 -/
theorem phaseProbe_extractablePower_eq
    (flux targetCount energyPerEvent efficiency : ℝ)
    (σ : PhaseBlindReadout ℝ) :
    extractablePower
        { flux := flux
          targetCount := targetCount
          energyPerEvent := energyPerEvent
          efficiency := efficiency
          crossSection := σ.read (shiftPhase phaseProbe 1) } =
      extractablePower
        { flux := flux
          targetCount := targetCount
          energyPerEvent := energyPerEvent
          efficiency := efficiency
          crossSection := σ.read phaseProbe } := by
  simpa [extractablePowerReadout] using
    (extractablePowerReadout flux targetCount energyPerEvent efficiency σ).blind
      phaseProbe 1

/-- 相位敏感功率换能器：定义上要求能区分某个纯相位平移。 -/
structure HiddenPhasePowerTransducer (R : FlowState → ℝ) : Prop where
  phaseSensitive : ∃ s φ, R (shiftPhase s φ) ≠ R s

/-- 相位盲功率读出不是相位敏感功率换能器。 -/
theorem extractablePowerReadout_not_hiddenPhasePowerTransducer
    (flux targetCount energyPerEvent efficiency : ℝ)
    (σ : PhaseBlindReadout ℝ) :
    ¬ HiddenPhasePowerTransducer
        ((extractablePowerReadout flux targetCount energyPerEvent efficiency σ).read) := by
  intro h
  exact phase_blind_not_transducer
    (extractablePowerReadout flux targetCount energyPerEvent efficiency σ)
    h.phaseSensitive

end ProjectionPhysics.HiddenPhasePowerNoGo
