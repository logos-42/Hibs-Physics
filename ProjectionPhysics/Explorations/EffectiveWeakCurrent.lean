-- ProjectionPhysics — EffectiveWeakCurrent：有效弱流耦合骨架
--
-- 第四层：在不引入 SU(2)_L × U(1)_Y 的前提下，只把“弱过程选择规则 + 有效流-流耦合”
-- 写成最小模板。它不是完整标准模型弱拉氏量；它是当前公设下可干净说出的有效极限。

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import ProjectionPhysics.Explorations.FlowStateSpace
import ProjectionPhysics.Explorations.NeutrinoPhenomenology

namespace ProjectionPhysics.EffectiveWeakCurrent

open ProjectionPhysics
open ProjectionPhysics.FlowStateSpace
open ProjectionPhysics.NeutrinoPhenomenology

/-- 从流动态导出的有效流。 -/
def flowCurrent (s : FlowState) (t x : ℤ) : ℝ :=
  chargeSeed s t x

/-- 最小有效耦合密度：g · J_hidden · J_matter。 -/
def effectiveLDensity (g : ℝ) (a b : FlowState) (t x : ℤ) : ℝ :=
  g * flowCurrent a t x * flowCurrent b t x

@[simp] theorem effectiveLDensity_zero_coupling (a b : FlowState) (t x : ℤ) :
    effectiveLDensity 0 a b t x = 0 := by
  simp [effectiveLDensity]

/-- 反转一侧流，电流项变号。 -/
theorem effectiveLDensity_reverse_right (g : ℝ) (a b : FlowState) (t x : ℤ) :
    effectiveLDensity g a (reverseFlow b) t x = -effectiveLDensity g a b t x := by
  unfold effectiveLDensity flowCurrent
  rw [chargeSeed_reverse]
  ring

theorem effectiveLDensity_reverse_left (g : ℝ) (a b : FlowState) (t x : ℤ) :
    effectiveLDensity g (reverseFlow a) b t x = -effectiveLDensity g a b t x := by
  unfold effectiveLDensity flowCurrent
  rw [chargeSeed_reverse]
  ring

/-- 两侧都反转，密度不变。 -/
theorem effectiveLDensity_reverse_both (g : ℝ) (a b : FlowState) (t x : ℤ) :
    effectiveLDensity g (reverseFlow a) (reverseFlow b) t x =
      effectiveLDensity g a b t x := by
  unfold effectiveLDensity flowCurrent
  rw [chargeSeed_reverse, chargeSeed_reverse]
  ring

/-- 中性流不贡献有效弱耦合密度。 -/
theorem effectiveLDensity_zero_of_neutral_right {b : FlowState}
    (hb : NeutralAt b t x) (g : ℝ) (a : FlowState) :
    effectiveLDensity g a b t x = 0 := by
  have hb' : flowCurrent b t x = 0 := by
    simpa [flowCurrent, NeutralAt] using hb
  unfold effectiveLDensity
  rw [hb']
  ring

/-- 弱顶点选择规则沿用已证 neutrino phenomenology。 -/
theorem nuL_vertex : weakAllowed nuL := weakAllowed_nuL
theorem antiNuR_vertex : weakAllowed antiNuR := weakAllowed_antiNuR
theorem nuR_no_vertex : ¬ weakAllowed nuR := not_weakAllowed_nuR
theorem antiNuL_no_vertex : ¬ weakAllowed antiNuL := not_weakAllowed_antiNuL

/-- 完整 SM 弱拉氏量不是由该有效模板推出。 -/
def FullWeakLagrangianFromEffectiveCurrent : Prop := False

theorem full_weak_lagrangian_not_from_effective_current :
    ¬ FullWeakLagrangianFromEffectiveCurrent := by
  intro h
  exact h

end ProjectionPhysics.EffectiveWeakCurrent
