-- ProjectionPhysics — SpectralSelectionRule：从“源等于谱模”选出谱标签
--
-- 本模块把 HiddenSourceSpectrum 中抽象的谱选择 r : α → κ 推进为结构条件：
--   1. ExactSpectralSources：每个味源都精确等于某个谱模；
--   2. selectionRule 用 Classical.choose 选出该谱模；
--   3. 唯一性：任何满足同一条件的规则都等于 selectionRule；
--   4. 单射性：源正交归一 + 谱模正交归一 ⇒ selectionRule 单射；
--   5. PMNS：由该条件生成的味谱给 δ_{k, selectionRule E a}。
--
-- 边界：不推出具体三代编号或 PMNS 角数值；不引入新本体。

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

import ProjectionPhysics.Explorations.HiddenSourceSpectrum
import ProjectionPhysics.Explorations.HiddenFiberSpectrum
import ProjectionPhysics.Explorations.HiddenSourceCoupling

namespace ProjectionPhysics.SpectralSelectionRule

open scoped BigOperators

open ProjectionPhysics
open ProjectionPhysics.HiddenFiberSpectrum
open ProjectionPhysics.HiddenSourceSpectrum
open ProjectionPhysics.HiddenSourceCoupling

/-- 精确谱源数据：每个味源都是谱基中的某个模。 -/
structure ExactSpectralSources {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (S : HiddenSourceSpectrum ι κ) (α : Type) where
  sources : α → ProjectionPhysics.HiddenFiberSpectrum.HiddenVector ι
  exists_mode : ∀ a : α, ∃ k : κ, sources a = S.basis.modes k

/-- 从“源等于某个谱模”的结构条件中选出谱标签。 -/
noncomputable def selectionRule {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {S : HiddenSourceSpectrum ι κ} {α : Type} (E : ExactSpectralSources S α) : α → κ :=
  fun a => Classical.choose (E.exists_mode a)

/-- 被选出的谱模确实等于源。 -/
theorem selectionRule_spec {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {S : HiddenSourceSpectrum ι κ} {α : Type} (E : ExactSpectralSources S α) (a : α) :
    E.sources a = S.basis.modes (selectionRule E a) := by
  exact Classical.choose_spec (E.exists_mode a)

/-- 两个谱模若都等于同一源，则谱标签相同。 -/
theorem mode_index_unique_of_source {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {S : HiddenSourceSpectrum ι κ} {α : Type} (E : ExactSpectralSources S α)
    (a : α) {k l : κ}
    (hk : E.sources a = S.basis.modes k)
    (hl : E.sources a = S.basis.modes l) : k = l := by
  have hkk : dot (E.sources a) (E.sources a) = 1 := by
    rw [hk, S.basis.orthonormal]
    simp
  have hkl : dot (S.basis.modes k) (S.basis.modes l) = 1 := by
    rw [← hk, ← hl]
    exact hkk
  rw [S.basis.orthonormal] at hkl
  by_cases h : k = l
  · exact h
  · simp [h] at hkl

/-- 满足“源等于谱模”的规则唯一；选择规则就是该唯一规则。 -/
theorem selectionRule_unique {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {S : HiddenSourceSpectrum ι κ} {α : Type} (E : ExactSpectralSources S α)
    {r : α → κ} (hr : ∀ a : α, E.sources a = S.basis.modes (r a)) :
    r = selectionRule E := by
  funext a
  exact mode_index_unique_of_source E a (hr a) (selectionRule_spec E a)

/-- 源正交归一且谱模正交归一时，选择规则单射。 -/
theorem selectionRule_injective {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {S : HiddenSourceSpectrum ι κ} {α : Type} [DecidableEq α]
    (E : ExactSpectralSources S α)
    (hs : ∀ a b : α, dot (E.sources a) (E.sources b) = if a = b then 1 else 0) :
    Function.Injective (selectionRule E) := by
  intro a b hab
  by_contra hne
  have hmode : dot (E.sources a) (E.sources b) = 1 := by
    rw [selectionRule_spec E a, selectionRule_spec E b, hab, S.basis.orthonormal]
    simp
  have hsource : dot (E.sources a) (E.sources b) = 0 := by
    simpa [hne] using hs a b
  linarith

/-- 精确谱源加源正交归一，生成同一谱基上的 FlavourSpectrum。 -/
noncomputable def exactFlavourSpectrum {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {S : HiddenSourceSpectrum ι κ} {α : Type} [Fintype α] [DecidableEq α]
    (E : ExactSpectralSources S α)
    (hs : ∀ a b : α, dot (E.sources a) (E.sources b) = if a = b then 1 else 0) :
    FlavourSpectrum ι α κ :=
  { basis := S.basis
    sources := E.sources
    source_orthonormal := hs }

/-- 由精确选择生成的 PMNS 行是 delta：U a k = 1 当且仅当 k 是 a 的谱模。 -/
theorem exactFlavourSpectrum_pmns_delta {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {S : HiddenSourceSpectrum ι κ} {α : Type} [Fintype α] [DecidableEq α]
    (E : ExactSpectralSources S α)
    (hs : ∀ a b : α, dot (E.sources a) (E.sources b) = if a = b then 1 else 0)
    (a : α) (k : κ) :
    pmns (exactFlavourSpectrum E hs) a k = if k = selectionRule E a then 1 else 0 := by
  unfold pmns exactFlavourSpectrum
  change dot (E.sources a) (S.basis.modes k) = if k = selectionRule E a then 1 else 0
  rw [selectionRule_spec E a]
  rw [S.basis.orthonormal]
  by_cases h : k = selectionRule E a
  · subst k
    simp
  · have h' : selectionRule E a ≠ k := by
      intro hsk
      exact h hsk.symm
    simp [h, h']

/-- 该 delta PMNS 的行单位性继承 HiddenFiberSpectrum 的一般结论。 -/
theorem exactFlavourSpectrum_pmns_row_unitary {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {S : HiddenSourceSpectrum ι κ} {α : Type} [Fintype α] [DecidableEq α]
    (E : ExactSpectralSources S α)
    (hs : ∀ a b : α, dot (E.sources a) (E.sources b) = if a = b then 1 else 0) :
    rowUnitaryReal (pmns (exactFlavourSpectrum E hs)) := by
  exact pmns_row_unitary (exactFlavourSpectrum E hs)

/-- 边界：本模块只选出抽象的谱标签；具体三代对应与 PMNS 角数值不由本模块推出。 -/
def SpecificGenerationCorrespondence : Prop := False

theorem not_derive_specific_generation_correspondence :
    ¬ SpecificGenerationCorrespondence := by
  intro h
  exact h

end ProjectionPhysics.SpectralSelectionRule
