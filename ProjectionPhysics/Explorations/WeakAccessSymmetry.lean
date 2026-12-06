-- ProjectionPhysics — WeakAccessSymmetry：弱访问在流动反演下的对称性
--
-- 本模块把当前有效弱流模板
--   effectiveLDensity g a b t x = g · J_a(t,x) · J_b(t,x)
-- 下弱访问的非零性对称性写成 Lean：
--   单侧反演让有效拉氏密度变号，非零性不变；
--   双侧反演让密度完全不变，弱访问逐字不变。
--
-- 诚实边界：
--   这是当前 `g J_a J_b` 有效模板的对称性，不是完整 SM 弱顶点的对称性。
--   不新增物理公设；任何真实弱顶点都必须先给出新的耦合定义，并接受独立实验判决。

import Mathlib.Basic.Real.Basic
import ProjectionPhysics.Explorations.FlowStateSpace
import ProjectionPhysics.Explorations.EffectiveWeakCurrent
import ProjectionPhysics.Explorations.WeakVertexAccessNoGo

namespace ProjectionPhysics.WeakAccessSymmetry

open ProjectionPhysics
open ProjectionPhysics.FlowStateSpace
open ProjectionPhysics.EffectiveWeakCurrent
open ProjectionPhysics.WeakVertexAccessNoGo

/-! ### WAS1. 单侧反演：密度变号但非零性不变 -/

theorem weakAccess_reverse_left_iff (g : ℝ) (a b : FlowState) (t x : ℤ) :
    WeakAccess g (reverseFlow a) b t x ↔ WeakAccess g a b t x := by
  unfold WeakAccess
  rw [effectiveLDensity_reverse_left]
  simp

theorem weakAccess_reverse_right_iff (g : ℝ) (a b : FlowState) (t x : ℤ) :
    WeakAccess g a (reverseFlow b) t x ↔ WeakAccess g a b t x := by
  unfold WeakAccess
  rw [effectiveLDensity_reverse_right]
  simp

/-! ### WAS2. 双侧反演：密度不变 -/

theorem weakAccess_reverse_both_iff (g : ℝ) (a b : FlowState) (t x : ℤ) :
    WeakAccess g (reverseFlow a) (reverseFlow b) t x ↔ WeakAccess g a b t x := by
  unfold WeakAccess
  rw [effectiveLDensity_reverse_both]

/-! ### WAS3. 反演的对合性反映在弱访问上 -/

theorem weakAccess_reverseFlow_involutive_left (g : ℝ) (a b : FlowState) (t x : ℤ) :
    WeakAccess g (reverseFlow (reverseFlow a)) b t x ↔ WeakAccess g a b t x := by
  rw [reverseFlow_involutive a]

theorem weakAccess_reverseFlow_involutive_right (g : ℝ) (a b : FlowState) (t x : ℤ) :
    WeakAccess g a (reverseFlow (reverseFlow b)) t x ↔ WeakAccess g a b t x := by
  rw [reverseFlow_involutive b]

/-! ### WAS4. 中性态反演后仍不提供弱访问 -/

theorem weakAccess_neutral_reverse_left {a : FlowState} (ha : NeutralAt a t x)
    (g : ℝ) (b : FlowState) : ¬ WeakAccess g (reverseFlow a) b t x := by
  exact neutral_left_no_weak_access (neutralAt_reverse ha) g b

theorem weakAccess_neutral_reverse_right {b : FlowState} (hb : NeutralAt b t x)
    (g : ℝ) (a : FlowState) : ¬ WeakAccess g a (reverseFlow b) t x := by
  exact neutral_right_no_weak_access (neutralAt_reverse hb) g a

end ProjectionPhysics.WeakAccessSymmetry
