-- ProjectionPhysics — HiddenPhaseTransducerNoGo：隐相位换能判死
--
-- leo（2026-12-06）：继续推进“中微子能量提取 / 隐相位换能 / 无线能源”线索。
-- 本模块不再新增物理公设，只证明当前已定义通道的一个结构事实：
--   FlowStateSpace.shiftPhase 只移动 hiddenPhase，不动 C 与 mu；
--   因此 chargeSeed / flowCurrent / effectiveLDensity / massFactor 都看不见
--   纯隐相位平移。要让隐相位可观测，必须新增 hiddenPhase → C 或
--   hiddenPhase → mu 的映射；那不是本模块引入的。
--
-- 诚实边界：
--   这不是“宇宙中隐相位永远不可观测”的定理；它是“当前定义通道不可分辨”。
--   任何真实换能器都必须先给出新的耦合定义，并接受独立实验判决。

import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.NormNum
import ProjectionPhysics.Explorations.FlowStateSpace
import ProjectionPhysics.Explorations.EffectiveWeakCurrent

namespace ProjectionPhysics.HiddenPhaseTransducerNoGo

open ProjectionPhysics
open ProjectionPhysics.FlowStateSpace
open ProjectionPhysics.EffectiveWeakCurrent

/-! ### HPT1. 相位盲读出 -/

/-- 相位盲读出：读值在 `shiftPhase` 下不变。 -/
structure PhaseBlindReadout (α : Type) where
  read : FlowState → α
  blind : ∀ s φ, read (shiftPhase s φ) = read s

/-- 电荷读出是相位盲的。 -/
def chargeReadout (t x : ℤ) : PhaseBlindReadout ℝ where
  read s := chargeSeed s t x
  blind s φ := by
    rfl

/-- 有效流读出是相位盲的。 -/
def flowCurrentReadout (t x : ℤ) : PhaseBlindReadout ℝ where
  read s := flowCurrent s t x
  blind s φ := by
    rfl

/-- 有效弱流密度（左态可变）是相位盲的。 -/
def effectiveLDensityLeftReadout
    (g : ℝ) (b : FlowState) (t x : ℤ) : PhaseBlindReadout ℝ where
  read a := effectiveLDensity g a b t x
  blind s φ := by
    rfl

/-- 有效弱流密度（右态可变）是相位盲的。 -/
def effectiveLDensityRightReadout
    (g : ℝ) (a : FlowState) (t x : ℤ) : PhaseBlindReadout ℝ where
  read b := effectiveLDensity g a b t x
  blind s φ := by
    rfl

/-- 质量响应因子是相位盲的。 -/
def massFactorReadout : PhaseBlindReadout ℝ where
  read s := massFactor s
  blind s φ := by
    rfl

/-! ### HPT2. 相位盲读出不能做相位换能器 -/

/-- 能分辨相位平移的读出，定义上必须存在一对被区分的态。 -/
structure HiddenPhaseTransducer (α : Type) where
  read : FlowState → α
  phaseSensitive : ∃ s φ, read (shiftPhase s φ) ≠ read s

/-- 任何相位盲读出都不能是隐相位换能器。 -/
theorem phase_blind_not_transducer {α : Type} (R : PhaseBlindReadout α) :
    ¬ ∃ s φ, R.read (shiftPhase s φ) ≠ R.read s := by
  rintro ⟨s, φ, h⟩
  exact h (R.blind s φ)

/-- 电荷读出不能做隐相位换能器。 -/
theorem chargeReadout_not_transducer (t x : ℤ) :
    ¬ ∃ s φ, (chargeReadout t x).read (shiftPhase s φ) ≠
      (chargeReadout t x).read s :=
  phase_blind_not_transducer (chargeReadout t x)

/-- 有效流读出不能做隐相位换能器。 -/
theorem flowCurrentReadout_not_transducer (t x : ℤ) :
    ¬ ∃ s φ, (flowCurrentReadout t x).read (shiftPhase s φ) ≠
      (flowCurrentReadout t x).read s :=
  phase_blind_not_transducer (flowCurrentReadout t x)

/-- 质量响应读出不能做隐相位换能器。 -/
theorem massFactorReadout_not_transducer :
    ¬ ∃ s φ, massFactorReadout.read (shiftPhase s φ) ≠
      massFactorReadout.read s :=
  phase_blind_not_transducer massFactorReadout

/-! ### HPT3. 隐相位确实可以变，但三通道不变 -/

/-- 最小见证态：零空间流、探针隐相位、零质量取消。 -/
noncomputable def phaseProbe : FlowState where
  C := fun _ _ => 0
  hiddenPhase := fun θ => if θ = 0 then 1 else 0
  mu := 0

/-- 见证态的相位平移真的改变了 hiddenPhase。 -/
theorem phaseProbe_hiddenPhase_changes :
    (shiftPhase phaseProbe 1).hiddenPhase 0 ≠ phaseProbe.hiddenPhase 0 := by
  norm_num [shiftPhase, phaseProbe]

/-- 见证态的空间流散度为零。 -/
theorem phaseProbe_chargeSeed_zero (t x : ℤ) :
    chargeSeed phaseProbe t x = 0 := by
  simp [chargeSeed, Dx, phaseProbe]

/-- 纯相位平移不改变电荷、有效流、有效弱流和质量响应。 -/
theorem phaseProbe_shift_channels_invisible
    (φ g : ℝ) (t x : ℤ) (b : FlowState) :
    chargeSeed (shiftPhase phaseProbe φ) t x = chargeSeed phaseProbe t x ∧
    flowCurrent (shiftPhase phaseProbe φ) t x = flowCurrent phaseProbe t x ∧
    effectiveLDensity g (shiftPhase phaseProbe φ) b t x =
      effectiveLDensity g phaseProbe b t x ∧
    massFactor (shiftPhase phaseProbe φ) = massFactor phaseProbe := by
  exact ⟨
    (chargeReadout t x).blind phaseProbe φ,
    (flowCurrentReadout t x).blind phaseProbe φ,
    (effectiveLDensityLeftReadout g b t x).blind phaseProbe φ,
    massFactorReadout.blind phaseProbe φ⟩

/-- 任意相位盲读出在见证平移上给出相同读数。 -/
theorem phase_probe_blind_readout_eq {α : Type}
    (R : PhaseBlindReadout α) :
    R.read (shiftPhase phaseProbe 1) = R.read phaseProbe :=
  R.blind phaseProbe 1

end ProjectionPhysics.HiddenPhaseTransducerNoGo
