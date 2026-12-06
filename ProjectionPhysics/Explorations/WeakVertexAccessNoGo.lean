-- ProjectionPhysics — WeakVertexAccessNoGo：弱访问判死
--
-- 本模块只在当前有效弱流模板下证明结构性判死：
--   effectiveLDensity g a b t x = g · J_a(t,x) · J_b(t,x)
-- 因此 WeakAccess 要求 g ≠ 0 且两侧 flowCurrent 都非零。
-- 中性态、neutrino-like FlowState 在该模板下不提供弱访问。
--
-- 诚实边界：
--   这是当前 effectiveLDensity = g J_a J_b 有效模板的判死，
--   不是完整 SM 弱拉氏量的判死。任何真实弱顶点都必须先给出新的
--   耦合定义，并接受独立实验判决；本模块不新增物理公设。

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import ProjectionPhysics.Explorations.FlowStateSpace
import ProjectionPhysics.Explorations.EffectiveWeakCurrent
import ProjectionPhysics.Explorations.HiddenPhaseTransducerNoGo

namespace ProjectionPhysics.WeakVertexAccessNoGo

open ProjectionPhysics
open ProjectionPhysics.FlowStateSpace
open ProjectionPhysics.EffectiveWeakCurrent
open ProjectionPhysics.HiddenPhaseTransducerNoGo

/-! ### WVA1. 弱访问定义 -/

/-- 弱访问：当前有效弱流密度非零。 -/
def WeakAccess (g : ℝ) (a b : FlowState) (t x : ℤ) : Prop :=
  effectiveLDensity g a b t x ≠ 0

/-! ### WVA2. 弱访问等价于三个非零条件 -/

theorem weakAccess_iff_nonzero (g : ℝ) (a b : FlowState) (t x : ℤ) :
    WeakAccess g a b t x ↔
      g ≠ 0 ∧ flowCurrent a t x ≠ 0 ∧ flowCurrent b t x ≠ 0 := by
  unfold WeakAccess effectiveLDensity
  constructor
  · intro h
    have hmul := mul_ne_zero_iff.mp h
    have hga := mul_ne_zero_iff.mp hmul.1
    exact ⟨hga.1, hga.2, hmul.2⟩
  · rintro ⟨hg, hja, hjb⟩
    exact mul_ne_zero (mul_ne_zero hg hja) hjb

theorem weakAccess_requires_nonzero_coupling (h : WeakAccess g a b t x) :
    g ≠ 0 :=
  (weakAccess_iff_nonzero g a b t x).mp h |>.1

theorem weakAccess_requires_nonzero_current_left (h : WeakAccess g a b t x) :
    flowCurrent a t x ≠ 0 :=
  (weakAccess_iff_nonzero g a b t x).mp h |>.2.1

theorem weakAccess_requires_nonzero_current_right (h : WeakAccess g a b t x) :
    flowCurrent b t x ≠ 0 :=
  (weakAccess_iff_nonzero g a b t x).mp h |>.2.2

/-! ### WVA3. 中性态与 neutrino-like 态不提供弱访问 -/

theorem neutral_left_no_weak_access {a : FlowState} (ha : NeutralAt a t x)
    (g : ℝ) (b : FlowState) : ¬ WeakAccess g a b t x := by
  intro h
  apply weakAccess_requires_nonzero_current_left h
  simpa [flowCurrent, NeutralAt] using ha

theorem neutral_right_no_weak_access {b : FlowState} (hb : NeutralAt b t x)
    (g : ℝ) (a : FlowState) : ¬ WeakAccess g a b t x := by
  intro h
  apply weakAccess_requires_nonzero_current_right h
  simpa [flowCurrent, NeutralAt] using hb

theorem neutrino_like_no_weak_access_left {a : FlowState}
    (ha : NeutrinoLikeState a) :
    ∀ b g t x, ¬ WeakAccess g a b t x := by
  intro b g t x
  exact neutral_left_no_weak_access (ha.1 t x) g b

/-! ### WVA4. 纯隐相位平移不改变弱访问 -/

theorem weakAccess_shiftPhase_iff_left (g : ℝ) (b : FlowState) (φ : ℝ)
    (a : FlowState) (t x : ℤ) :
    WeakAccess g (shiftPhase a φ) b t x ↔ WeakAccess g a b t x := by
  unfold WeakAccess
  have hblind : effectiveLDensity g (shiftPhase a φ) b t x =
      effectiveLDensity g a b t x :=
    (effectiveLDensityLeftReadout g b t x).blind a φ
  rw [hblind]

theorem weakAccess_shiftPhase_iff_right (g : ℝ) (a : FlowState) (φ : ℝ)
    (b : FlowState) (t x : ℤ) :
    WeakAccess g a (shiftPhase b φ) t x ↔ WeakAccess g a b t x := by
  unfold WeakAccess
  have hblind : effectiveLDensity g a (shiftPhase b φ) t x =
      effectiveLDensity g a b t x :=
    (effectiveLDensityRightReadout g a t x).blind b φ
  rw [hblind]

end ProjectionPhysics.WeakVertexAccessNoGo
