-- ProjectionPhysics — HiddenModeSpectrum：隐纤维闭合模态谱
--
-- 这是“干净实现路径”第一层：不引入粒子名词，只把 FlowState 的隐相位闭合类型
-- 组织成可枚举的模态。质量态稍后由这些模态做基底。
--
-- 输入：
--   · FlowState 的 hiddenPhase；
--   · VibrationStatistics 的 ClosureFactor σ；
--   · 一个可选 mu 值作为质量响应状态。
--
-- 可证：
--   · 相位平移保持同一个模态；
--   · σ=+1/-1 给玻色/费米型模态；
--   · 反号流动不改变隐相位闭合模态。

import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring
import ProjectionPhysics.Explorations.FlowStateSpace
import ProjectionPhysics.Explorations.VibrationStatistics

namespace ProjectionPhysics.HiddenModeSpectrum

open ProjectionPhysics
open ProjectionPhysics.FlowStateSpace
open ProjectionPhysics.VibrationStatistics

/-- 隐纤维闭合模态：一个 FlowState + 它的闭包相因子。 -/
structure HiddenMode where
  state : FlowState
  sigma : ℂ
  closure : ClosureFactor state.hiddenPhase sigma

/-- 玻色型隐模态。 -/
def IsBosonicMode (m : HiddenMode) : Prop := m.sigma = 1

/-- 费米型隐模态。 -/
def IsFermionicMode (m : HiddenMode) : Prop := m.sigma = -1

/-- 相位平移后的隐模态仍属于同一 σ 类。 -/
noncomputable def shiftMode (m : HiddenMode) (φ : ℝ) : HiddenMode :=
  { state := shiftPhase m.state φ
    sigma := m.sigma
    closure := shiftPhase_closure m.closure φ }

@[simp] theorem shiftMode_sigma (m : HiddenMode) (φ : ℝ) :
    (shiftMode m φ).sigma = m.sigma := rfl

theorem shiftMode_bosonic {m : HiddenMode} (h : IsBosonicMode m) (φ : ℝ) :
    IsBosonicMode (shiftMode m φ) := by
  simpa [IsBosonicMode] using h

theorem shiftMode_fermionic {m : HiddenMode} (h : IsFermionicMode m) (φ : ℝ) :
    IsFermionicMode (shiftMode m φ) := by
  simpa [IsFermionicMode] using h

/-- 质量态 = 隐模态 + μ 响应。 -/
structure MassMode where
  hidden : HiddenMode
  mu : ℝ

def massFactorOfMode (m : MassMode) : ℝ := 1 - m.mu

/-- 质量态在相位平移下保持 μ 与 σ。 -/
noncomputable def shiftMassMode (m : MassMode) (φ : ℝ) : MassMode :=
  { hidden := shiftMode m.hidden φ, mu := m.mu }

@[simp] theorem shiftMassMode_mu (m : MassMode) (φ : ℝ) :
    (shiftMassMode m φ).mu = m.mu := rfl

@[simp] theorem shiftMassMode_sigma (m : MassMode) (φ : ℝ) :
    (shiftMassMode m φ).hidden.sigma = m.hidden.sigma := rfl

theorem massFactor_shiftMassMode (m : MassMode) (φ : ℝ) :
    massFactorOfMode (shiftMassMode m φ) = massFactorOfMode m := rfl

/-- 反号流动不改变隐相位闭合模态。 -/
theorem reverseFlow_hidden_closure (m : HiddenMode) :
    ClosureFactor (reverseFlow m.state).hiddenPhase m.sigma := by
  simpa [reverseFlow] using m.closure

/-- 用反号流动构造同一 σ 的隐模态。 -/
def reverseHiddenMode (m : HiddenMode) : HiddenMode :=
  { state := reverseFlow m.state
    sigma := m.sigma
    closure := reverseFlow_hidden_closure m }

@[simp] theorem reverseHiddenMode_sigma (m : HiddenMode) :
    (reverseHiddenMode m).sigma = m.sigma := rfl

end ProjectionPhysics.HiddenModeSpectrum
