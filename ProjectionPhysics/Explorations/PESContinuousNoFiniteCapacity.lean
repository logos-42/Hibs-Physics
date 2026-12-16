-- ProjectionPhysics — PESContinuousNoFiniteCapacity：连续相位不能被有限容量单射编码
--
-- 上一轮说明闭包符号不决定完整紧致模；本轮推进到相位本身：
--   若每层相位取实数值（连续相位），则任何有限状态空间都不能忠实编码。
-- 具体：
--   1. 对任意 q，不存在单射 ℝ → Fin q；
--   2. 对任意有限类型 α 与 N>0，不存在单射 (Fin N → ℝ) → α；
--   3. 特别地，不存在从连续 N 层相位到 SignNestedState N 的单射。
--
-- 因此有限容量界 2^N 只适用于已经离散化/商化后的符号扇区；
-- 若要声称完整相位容量有限，必须额外给出相位离散化或物理等价商。
--
-- 不证明自然相位连续或离散；只证明两种模型不能混用。

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

import ProjectionPhysics.Explorations.PESHolographicSignSource

namespace ProjectionPhysics.PESContinuousNoFiniteCapacity

open ProjectionPhysics
open ProjectionPhysics.PESHolographicSignSource

/-- 有限槽不能忠实区分连续实数相位：ℝ → Fin q 永远不单射。 -/
theorem no_injective_real_to_fin (q : ℕ) (f : ℝ → Fin q) :
    ¬ Function.Injective f := by
  intro hf
  let g : Fin (q + 1) → ℝ := fun i => (i.val : ℝ)
  have hg : Function.Injective g := by
    intro i j hij
    have hcast : (i.val : ℝ) = (j.val : ℝ) := hij
    exact Fin.ext (by exact_mod_cast hcast)
  have hcomp : Function.Injective (f ∘ g) := hf.comp hg
  have hcard := Fintype.card_le_of_injective (f ∘ g) hcomp
  simp at hcard
  omega

/-- N 层连续实相位不能被任何有限状态空间单射编码（N>0）。 -/
theorem no_injective_continuous_nested_to_finite
    {α : Type} [Fintype α] {N : ℕ} (hN : 0 < N)
    (f : (Fin N → ℝ) → α) :
    ¬ Function.Injective f := by
  intro hf
  let i0 : Fin N := ⟨0, hN⟩
  let g : Fin (Fintype.card α + 1) → (Fin N → ℝ) :=
    fun i _ => (i.val : ℝ)
  have hg : Function.Injective g := by
    intro i j hij
    have hval := congrFun hij i0
    have hcast : (i.val : ℝ) = (j.val : ℝ) := by
      simpa [g] using hval
    exact Fin.ext (by exact_mod_cast hcast)
  have hcomp : Function.Injective (f ∘ g) := hf.comp hg
  have hcard := Fintype.card_le_of_injective (f ∘ g) hcomp
  simp at hcard
  omega

/-- 连续 N 层相位到一个符号嵌套态的单射不存在。 -/
theorem no_injective_continuous_phase_to_sign_nested
    {N : ℕ} (hN : 0 < N)
    (f : (Fin N → ℝ) → SignNestedState N) :
    ¬ Function.Injective f := by
  exact no_injective_continuous_nested_to_finite hN f

/-- 任意有限 q,N 的 q^N 槽都不能忠实编码完整连续 N 层相位：
    先把 q^N 槽视为有限目标，再应用有限目标定理。 -/
theorem no_injective_continuous_phase_to_finite_slots
    {N q : ℕ} (hN : 0 < N)
    (f : (Fin N → ℝ) → Fin (q ^ N)) :
    ¬ Function.Injective f := by
  exact no_injective_continuous_nested_to_finite hN f

/-- 边界：本模块不证明自然相位连续或离散。 -/
def EmpiricalContinuousPhaseExists : Prop := False

theorem empirical_continuous_phase_not_asserted :
    ¬ EmpiricalContinuousPhaseExists := by
  intro h
  exact h

end ProjectionPhysics.PESContinuousNoFiniteCapacity
