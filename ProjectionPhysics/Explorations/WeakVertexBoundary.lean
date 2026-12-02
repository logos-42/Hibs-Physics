-- ProjectionPhysics — WeakVertexBoundary：弱顶点的可证边界
--
-- 本模块把“弱手征”从裸标签推进为明确边界：
--   · 隐环流取向本身只给出 ν/ν̄ 的符号反向；
--   · left/right 不是取向符号推出的，而是额外的弱顶点表示映射；
--   · 在该映射下，可证反态选择与初态相反；
--   · 两种相反的初始约定都满足同一个取向反向约束，故取向符号不能单独区分它们。
--
-- 边界：本模块不推出完整弱相互作用、耦合、截面或 PMNS 数据。

import ProjectionPhysics.Explorations.NeutralHiddenOscillation

namespace ProjectionPhysics.WeakVertexBoundary

open ProjectionPhysics
open ProjectionPhysics.NeutralHiddenOscillation

variable {n : ℕ} [NeZero n]

/-- 手征标签：这是弱顶点的表示数据，不是隐环流自身的性质。 -/
inductive Chirality where
  | left
  | right
  deriving DecidableEq

namespace Chirality

/-- 手征反转。 -/
def opposite : Chirality → Chirality
  | left => right
  | right => left

@[simp] theorem opposite_left : opposite left = right := rfl
@[simp] theorem opposite_right : opposite right = left := rfl

theorem opposite_involutive (c : Chirality) : opposite (opposite c) = c := by
  cases c <;> rfl

end Chirality

/-- 弱顶点规则：把隐中微子态读入手征标签。此映射是额外假设。 -/
abbrev WeakVertexRule (n : ℕ) [NeZero n] := HiddenNeutrino n → Chirality

/-- 隐环流取向的符号读出。 -/
noncomputable def leptonSign (N : HiddenNeutrino n) : ℤ :=
  orientationSign (circulation N.hidden)

/-- ν/ν̄ 反向：取向符号在反态下变号。 -/
theorem anti_leptonSign (N : HiddenNeutrino n) :
    leptonSign (antiHiddenNeutrino N) = -leptonSign N := by
  unfold leptonSign
  exact anti_hidden_lepton_sign N

/-- 非零实数的取向符号只能是 ±1。 -/
theorem orientationSign_eq_one_or_neg_one {x : ℝ} (hx : x ≠ 0) :
    orientationSign x = 1 ∨ orientationSign x = -1 := by
  by_cases hpos : x > 0
  · left
    simp [orientationSign, hpos]
  · right
    have hxneg : x < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hx
    simp [orientationSign, hpos, hxneg]

/-- 隐中微子的取向符号只能是 ±1。 -/
theorem leptonSign_eq_one_or_neg_one (N : HiddenNeutrino n) :
    leptonSign N = 1 ∨ leptonSign N = -1 := by
  unfold leptonSign
  exact orientationSign_eq_one_or_neg_one N.circulation_nonzero

/-- 约定 A：正取向映到 left。 -/
def MapsPositiveToLeft (R : WeakVertexRule n) : Prop :=
  ∀ N, leptonSign N = 1 → R N = Chirality.left

/-- 约定 A：负取向映到 right。 -/
def MapsNegativeToRight (R : WeakVertexRule n) : Prop :=
  ∀ N, leptonSign N = -1 → R N = Chirality.right

/-- 约定 B：正取向映到 right。 -/
def MapsPositiveToRight (R : WeakVertexRule n) : Prop :=
  ∀ N, leptonSign N = 1 → R N = Chirality.right

/-- 约定 B：负取向映到 left。 -/
def MapsNegativeToLeft (R : WeakVertexRule n) : Prop :=
  ∀ N, leptonSign N = -1 → R N = Chirality.left

/-- 反态选择相反：约定 A 下的选择规则。 -/
theorem anti_rule_opposite_of_left_right
    (R : WeakVertexRule n)
    (hpos : MapsPositiveToLeft R)
    (hneg : MapsNegativeToRight R)
    (N : HiddenNeutrino n) :
    R (antiHiddenNeutrino N) = Chirality.opposite (R N) := by
  rcases leptonSign_eq_one_or_neg_one N with hN | hN
  · have hanti : leptonSign (antiHiddenNeutrino N) = -1 := by
      rw [anti_leptonSign N, hN]
    rw [hneg _ hanti, hpos _ hN]
    rfl
  · have hanti : leptonSign (antiHiddenNeutrino N) = 1 := by
      rw [anti_leptonSign N, hN]
      norm_num
    rw [hpos _ hanti, hneg _ hN]
    rfl

/-- 反态选择相反：约定 B 下的选择规则。 -/
theorem anti_rule_opposite_of_right_left
    (R : WeakVertexRule n)
    (hpos : MapsPositiveToRight R)
    (hneg : MapsNegativeToLeft R)
    (N : HiddenNeutrino n) :
    R (antiHiddenNeutrino N) = Chirality.opposite (R N) := by
  rcases leptonSign_eq_one_or_neg_one N with hN | hN
  · have hanti : leptonSign (antiHiddenNeutrino N) = -1 := by
      rw [anti_leptonSign N, hN]
    rw [hneg _ hanti, hpos _ hN]
    rfl
  · have hanti : leptonSign (antiHiddenNeutrino N) = 1 := by
      rw [anti_leptonSign N, hN]
      norm_num
    rw [hpos _ hanti, hneg _ hN]
    rfl

/-- 选择规则只要求反态相对初态反向。 -/
def AntiOpposite (R : WeakVertexRule n) : Prop :=
  ∀ N, R (antiHiddenNeutrino N) = Chirality.opposite (R N)

/-- 具体约定 A：正取向 left，负取向 right。 -/
noncomputable def leftPositiveRule : WeakVertexRule n :=
  fun N => if leptonSign N = 1 then Chirality.left else Chirality.right

/-- 具体约定 B：正取向 right，负取向 left。 -/
noncomputable def rightPositiveRule : WeakVertexRule n :=
  fun N => if leptonSign N = 1 then Chirality.right else Chirality.left

theorem leftPositiveRule_of_pos (N : HiddenNeutrino n) (h : leptonSign N = 1) :
    leftPositiveRule N = Chirality.left := by
  simp [leftPositiveRule, h]

theorem leftPositiveRule_of_neg (N : HiddenNeutrino n) (h : leptonSign N = -1) :
    leftPositiveRule N = Chirality.right := by
  simp [leftPositiveRule, h]

theorem rightPositiveRule_of_pos (N : HiddenNeutrino n) (h : leptonSign N = 1) :
    rightPositiveRule N = Chirality.right := by
  simp [rightPositiveRule, h]

theorem rightPositiveRule_of_neg (N : HiddenNeutrino n) (h : leptonSign N = -1) :
    rightPositiveRule N = Chirality.left := by
  simp [rightPositiveRule, h]

theorem leftPositiveRule_anti_opposite : AntiOpposite (leftPositiveRule (n := n)) := by
  intro N
  exact anti_rule_opposite_of_left_right
    leftPositiveRule leftPositiveRule_of_pos leftPositiveRule_of_neg N

theorem rightPositiveRule_anti_opposite : AntiOpposite (rightPositiveRule (n := n)) := by
  intro N
  exact anti_rule_opposite_of_right_left
    rightPositiveRule rightPositiveRule_of_pos rightPositiveRule_of_neg N

/-- 最小见证的取向为正。 -/
theorem leptonSign_unitHiddenNeutrino :
    leptonSign (unitHiddenNeutrino (n := n)) = 1 := by
  unfold leptonSign unitHiddenNeutrino
  rw [circulation_constant n 1]
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (NeZero.pos n)
  simp [orientationSign, hnpos]

/-- 两种约定在最小见证上给出相反手征。 -/
theorem leftPositiveRule_ne_rightPositiveRule_at_unit :
    leftPositiveRule (unitHiddenNeutrino (n := n)) ≠
      rightPositiveRule (unitHiddenNeutrino (n := n)) := by
  rw [leftPositiveRule_of_pos _ leptonSign_unitHiddenNeutrino,
      rightPositiveRule_of_pos _ leptonSign_unitHiddenNeutrino]
  intro h
  cases h

/-- No-go/boundary：取向反向约束本身不区分两种初始手征约定。 -/
theorem orientation_flip_does_not_determine_initial_chirality :
    ¬ (∀ R : WeakVertexRule n, AntiOpposite R →
        R = leftPositiveRule (n := n)) := by
  intro h
  have heq := h (rightPositiveRule (n := n)) rightPositiveRule_anti_opposite
  have hpoint :
      rightPositiveRule (unitHiddenNeutrino (n := n)) =
        leftPositiveRule (unitHiddenNeutrino (n := n)) :=
    congrFun heq (unitHiddenNeutrino (n := n))
  exact leftPositiveRule_ne_rightPositiveRule_at_unit hpoint.symm

/-- 精确边界：同一个取向反向数据兼容两种相反约定，且二者可观测地不同。 -/
theorem orientation_sign_boundary :
    (∀ N : HiddenNeutrino n, leptonSign (antiHiddenNeutrino N) = -leptonSign N) ∧
    AntiOpposite (leftPositiveRule (n := n)) ∧
    AntiOpposite (rightPositiveRule (n := n)) ∧
    leftPositiveRule (unitHiddenNeutrino (n := n)) ≠
      rightPositiveRule (unitHiddenNeutrino (n := n)) := by
  exact ⟨anti_leptonSign,
    leftPositiveRule_anti_opposite,
    rightPositiveRule_anti_opposite,
    leftPositiveRule_ne_rightPositiveRule_at_unit⟩

/-- 本模块不推出完整弱相互作用。 -/
def FullWeakInteractionFromWeakVertexBoundary : Prop := False

theorem full_weak_interaction_not_from_weak_vertex_boundary :
    ¬ FullWeakInteractionFromWeakVertexBoundary := by
  intro h
  exact h

end ProjectionPhysics.WeakVertexBoundary
