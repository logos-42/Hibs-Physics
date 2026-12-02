-- ProjectionPhysics — WeakVertexRepresentation：弱顶点 holonomy/表示读出接口
--
-- 本模块把 WeakVertexBoundary 的额外 left/right 映射放进表示读出接口：
--   · 纯规范 trivial 表示只给取向符号；反态反向不决定初始 left/right；
--   · 非平凡缺陷 defect 表示允许外部选定正取向 → left；
--   · 一旦该外部选择连同反态反向约束给定，ν/ν̄ 的手征即可确定且相反。
--
-- 边界：本模块不推出自然选择 left 而不是 right；不推出完整弱相互作用、耦合或截面。

import ProjectionPhysics.Explorations.WeakVertexBoundary
import ProjectionPhysics.Explorations.HiddenBundleDefect

namespace ProjectionPhysics.WeakVertexRepresentation

open ProjectionPhysics
open ProjectionPhysics.NeutralHiddenOscillation
open ProjectionPhysics.WeakVertexBoundary
open ProjectionPhysics.HiddenBundleDefect

variable {n : ℕ} [NeZero n]

/-- hidden holonomy 的表示类别：纯规范或不可约缺陷。 -/
inductive RepresentationClass where
  | trivial
  | defect
  deriving DecidableEq

namespace RepresentationClass

/-- 由 plaquette holonomy 读出表示类别。 -/
noncomputable def ofHolonomy (h : EdgePhase) : RepresentationClass :=
  if h = 1 then trivial else defect

@[simp] theorem ofHolonomy_one : ofHolonomy (1 : EdgePhase) = trivial := by
  simp [ofHolonomy]

theorem ofHolonomy_ne_one {h : EdgePhase} (hh : h ≠ 1) : ofHolonomy h = defect := by
  simp [ofHolonomy, hh]

/-- 纯规范 holonomy 读出为 trivial。 -/
theorem pureGauge_ofHolonomy_trivial (g : Fin 4 → EdgePhase) :
    ofHolonomy (plaquetteHolonomy (pureGaugeEdges g)) = trivial := by
  rw [plaquetteHolonomy_pureGauge_one g]
  exact ofHolonomy_one

/-- 单边非平凡缺陷 holonomy 读出为 defect。 -/
theorem oneDefect_ofHolonomy_defect {d : EdgePhase} (hd : d ≠ 1) :
    ofHolonomy (plaquetteHolonomy (oneDefectEdges d)) = defect := by
  rw [plaquetteHolonomy_oneDefect]
  exact ofHolonomy_ne_one hd

end RepresentationClass

/-- 弱表示读出接口：表示类别 + 轻子号符号 → 手征。 -/
abbrev WeakRepresentationRule := RepresentationClass → ℤ → Chirality

/-- 在给定表示类别上，±1 符号满足反态反向。 -/
def AntiOppositeOnSignsAt (cls : RepresentationClass) (R : WeakRepresentationRule) : Prop :=
  ∀ s : ℤ, s = 1 ∨ s = -1 →
    R cls (-s) = Chirality.opposite (R cls s)

/-- 正符号映到 left 的示例读出。 -/
def signLeftPositiveRule : WeakRepresentationRule :=
  fun _ s => if s = 1 then Chirality.left else Chirality.right

/-- 正符号映到 right 的示例读出。 -/
def signRightPositiveRule : WeakRepresentationRule :=
  fun _ s => if s = 1 then Chirality.right else Chirality.left

theorem signLeftPositiveRule_antiOppositeAt (cls : RepresentationClass) :
    AntiOppositeOnSignsAt cls signLeftPositiveRule := by
  intro s hs
  rcases hs with rfl | rfl <;> simp [signLeftPositiveRule]

theorem signRightPositiveRule_antiOppositeAt (cls : RepresentationClass) :
    AntiOppositeOnSignsAt cls signRightPositiveRule := by
  intro s hs
  rcases hs with rfl | rfl <;> simp [signRightPositiveRule]

/-- trivial no-go：反态反向不把初始手征定为 left。 -/
theorem trivial_does_not_determine_left :
    ¬ (∀ R : WeakRepresentationRule,
        AntiOppositeOnSignsAt RepresentationClass.trivial R →
        R RepresentationClass.trivial (1 : ℤ) = Chirality.left) := by
  intro h
  have hr := h signRightPositiveRule
    (signRightPositiveRule_antiOppositeAt RepresentationClass.trivial)
  simp [signRightPositiveRule] at hr

/-- trivial no-go：反态反向不把初始手征定为 right。 -/
theorem trivial_does_not_determine_right :
    ¬ (∀ R : WeakRepresentationRule,
        AntiOppositeOnSignsAt RepresentationClass.trivial R →
        R RepresentationClass.trivial (1 : ℤ) = Chirality.right) := by
  intro h
  have hl := h signLeftPositiveRule
    (signLeftPositiveRule_antiOppositeAt RepresentationClass.trivial)
  simp [signLeftPositiveRule] at hl

/-- 外部选择：defect 表示中正取向映到 left。 -/
def defectMapsPositiveToLeft (R : WeakRepresentationRule) : Prop :=
  R RepresentationClass.defect (1 : ℤ) = Chirality.left

/-- 与外部选择相容的负取向读出。 -/
def defectMapsNegativeToRight (R : WeakRepresentationRule) : Prop :=
  R RepresentationClass.defect (-1 : ℤ) = Chirality.right

/-- 外部选择 left 加上反态反向，推出负取向 right。 -/
theorem defectMapsNegativeToRight_of_mapsPositiveToLeft
    (R : WeakRepresentationRule)
    (hanti : AntiOppositeOnSignsAt RepresentationClass.defect R)
    (hpos : defectMapsPositiveToLeft R) :
    defectMapsNegativeToRight R := by
  have h := hanti (1 : ℤ) (Or.inl rfl)
  have hpos' : R RepresentationClass.defect (1 : ℤ) = Chirality.left := hpos
  rw [hpos'] at h
  simpa [defectMapsNegativeToRight] using h

/-- defect 类中符号已经确定手征：正 left，负 right。 -/
theorem defect_chirality_of_mapsPositiveToLeft
    (R : WeakRepresentationRule)
    (hanti : AntiOppositeOnSignsAt RepresentationClass.defect R)
    (hpos : defectMapsPositiveToLeft R)
    (N : HiddenNeutrino n) :
    R RepresentationClass.defect (leptonSign N) =
      if leptonSign N = 1 then Chirality.left else Chirality.right := by
  rcases leptonSign_eq_one_or_neg_one N with hN | hN
  · rw [hN]
    simpa [defectMapsPositiveToLeft] using hpos
  · have hneg := defectMapsNegativeToRight_of_mapsPositiveToLeft R hanti hpos
    rw [hN]
    simpa [defectMapsNegativeToRight] using hneg

/-- defect 类中 ν/ν̄ 的手征相反。 -/
theorem defect_anti_chirality_opposite
    (R : WeakRepresentationRule)
    (hanti : AntiOppositeOnSignsAt RepresentationClass.defect R)
    (N : HiddenNeutrino n) :
    R RepresentationClass.defect (leptonSign (antiHiddenNeutrino N)) =
      Chirality.opposite (R RepresentationClass.defect (leptonSign N)) := by
  rw [anti_leptonSign N]
  exact hanti (leptonSign N) (leptonSign_eq_one_or_neg_one N)

/-- 在外部选择 left 下，ν/ν̄ 的具体手征可确定且相反。 -/
theorem defect_pair_determined_of_mapsPositiveToLeft
    (R : WeakRepresentationRule)
    (hanti : AntiOppositeOnSignsAt RepresentationClass.defect R)
    (hpos : defectMapsPositiveToLeft R)
    (N : HiddenNeutrino n) :
    (R RepresentationClass.defect (leptonSign N) =
        if leptonSign N = 1 then Chirality.left else Chirality.right) ∧
    (R RepresentationClass.defect (leptonSign (antiHiddenNeutrino N)) =
        Chirality.opposite (R RepresentationClass.defect (leptonSign N))) := by
  exact ⟨defect_chirality_of_mapsPositiveToLeft R hanti hpos N,
    defect_anti_chirality_opposite R hanti N⟩

/-- 缺陷表示规则示例 A：正取向 left；这是外部选择。 -/
def defectPositiveLeftRule : WeakRepresentationRule :=
  fun cls s =>
    match cls with
    | .trivial => if s = 1 then Chirality.left else Chirality.right
    | .defect => if s = 1 then Chirality.left else Chirality.right

/-- 缺陷表示规则示例 B：正取向 right；同样是另一个外部选择。 -/
def defectPositiveRightRule : WeakRepresentationRule :=
  fun cls s =>
    match cls with
    | .trivial => if s = 1 then Chirality.left else Chirality.right
    | .defect => if s = 1 then Chirality.right else Chirality.left

theorem defectPositiveLeftRule_antiOppositeAt :
    AntiOppositeOnSignsAt RepresentationClass.defect defectPositiveLeftRule := by
  intro s hs
  rcases hs with rfl | rfl <;> simp [defectPositiveLeftRule]

theorem defectPositiveRightRule_antiOppositeAt :
    AntiOppositeOnSignsAt RepresentationClass.defect defectPositiveRightRule := by
  intro s hs
  rcases hs with rfl | rfl <;> simp [defectPositiveRightRule]

theorem defectPositiveLeftRule_isExternalChoice :
    defectMapsPositiveToLeft defectPositiveLeftRule := by
  simp [defectMapsPositiveToLeft, defectPositiveLeftRule]

theorem defectPositiveRightRule_isAlternativeExternalChoice :
    ¬ defectMapsPositiveToLeft defectPositiveRightRule := by
  simp [defectMapsPositiveToLeft, defectPositiveRightRule]

/-- 未推出自然选择 left 而不是 right。 -/
theorem no_natural_left_from_defect_representation :
    ¬ (∀ R : WeakRepresentationRule,
        AntiOppositeOnSignsAt RepresentationClass.defect R →
        defectMapsPositiveToLeft R) := by
  intro h
  exact defectPositiveRightRule_isAlternativeExternalChoice
    (h defectPositiveRightRule defectPositiveRightRule_antiOppositeAt)

/-- 边界：本模块不推出完整弱相互作用、耦合或截面。 -/
def FullWeakInteractionFromWeakRepresentation : Prop := False
def CouplingsAndCrossSectionsFromWeakRepresentation : Prop := False

theorem weak_interaction_boundary :
    ¬ FullWeakInteractionFromWeakRepresentation ∧
      ¬ CouplingsAndCrossSectionsFromWeakRepresentation := by
  simp [FullWeakInteractionFromWeakRepresentation,
    CouplingsAndCrossSectionsFromWeakRepresentation]

end ProjectionPhysics.WeakVertexRepresentation
