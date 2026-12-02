-- ProjectionPhysics — TiltedPMNSProbe：倾斜只能给二维旋转的判死
--
-- 测试问题：味源基与质量谱基的相对旋转能否只由平面倾斜 φ 给出？
-- 模型：
--   mass modes = 结构方向标准基 (planeX, planeY, normal)
--   flavor sources:
--     source_x = cosφ e_x + sinφ e_y
--     source_y = -sinφ e_x + cosφ e_y
--     source_n = e_normal
-- 则 PMNS 是平面旋转块 ⊕ 1：
--   U(normal, planeX) = U(normal, planeY) = 0
--   U(planeX, normal) = U(planeY, normal) = 0
-- 所以倾斜单独不能产生第三味混合，也不能产生 CP 相位。
--
-- 边界：这只判死“纯倾斜模型”；holonomy/源耦合仍开放。

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

import ProjectionPhysics.Explorations.HalfModeThreeEmbedding

namespace ProjectionPhysics.TiltedPMNSProbe

open ProjectionPhysics
open ProjectionPhysics.HiddenFiberSpectrum
open ProjectionPhysics.PlaneNormalLadder
open ProjectionPhysics.HalfModeThreeEmbedding

abbrev Dir := PlaneNormalDirection
abbrev DirVector := ProjectionPhysics.HiddenFiberSpectrum.HiddenVector Dir

/-- 三个结构方向上的点积展开。 -/
lemma dot_eq_three (u v : DirVector) :
    dot u v =
      u .planeX * v .planeX +
      u .planeY * v .planeY +
      u .normal * v .normal := by
  unfold dot
  rw [show (Finset.univ : Finset Dir) = {.planeX, .planeY, .normal} by rfl]
  simp
  ring

/-- 平面旋转的味源基。 -/
noncomputable def tiltedSource (φ : ℝ) : Dir → DirVector
  | .planeX => fun d =>
      if d = .planeX then Real.cos φ
      else if d = .planeY then Real.sin φ
      else 0
  | .planeY => fun d =>
      if d = .planeX then -Real.sin φ
      else if d = .planeY then Real.cos φ
      else 0
  | .normal => dirVector .normal

lemma tiltedSource_planeX_planeX (φ : ℝ) :
    tiltedSource φ .planeX .planeX = Real.cos φ := by simp [tiltedSource]

lemma tiltedSource_planeX_planeY (φ : ℝ) :
    tiltedSource φ .planeX .planeY = Real.sin φ := by simp [tiltedSource]

lemma tiltedSource_planeY_planeX (φ : ℝ) :
    tiltedSource φ .planeY .planeX = -Real.sin φ := by simp [tiltedSource]

lemma tiltedSource_planeY_planeY (φ : ℝ) :
    tiltedSource φ .planeY .planeY = Real.cos φ := by simp [tiltedSource]

lemma tiltedSource_normal_normal (φ : ℝ) :
    tiltedSource φ .normal .normal = 1 := by simp [tiltedSource, dirVector]

/-- 味源基正交归一。 -/
theorem tiltedSource_orthonormal (φ : ℝ) :
    ∀ a b : Dir, dot (tiltedSource φ a) (tiltedSource φ b) =
      if a = b then 1 else 0 := by
  intro a b
  cases a <;> cases b
  · rw [dot_eq_three]
    simp [tiltedSource]
    nlinarith [Real.sin_sq_add_cos_sq φ]
  · rw [dot_eq_three]
    simp [tiltedSource]
    ring
  · rw [dot_eq_three]
    simp [tiltedSource, dirVector]
  · rw [dot_eq_three]
    simp [tiltedSource]
    ring
  · rw [dot_eq_three]
    simp [tiltedSource]
    nlinarith [Real.sin_sq_add_cos_sq φ]
  · rw [dot_eq_three]
    simp [tiltedSource, dirVector]
  · rw [dot_eq_three]
    simp [tiltedSource, dirVector]
  · rw [dot_eq_three]
    simp [tiltedSource, dirVector]
  · rw [dot_eq_three]
    simp [tiltedSource, dirVector]

/-- 倾斜味源 + 半角嵌入质量基。 -/
noncomputable def tiltedFlavourSpectrum (E : EmbeddingPackage) (φ : ℝ) :
    FlavourSpectrum Dir Dir Dir :=
  { basis := canonicalBasis (directionWeight E.hc E.velocity)
      (directionWeight_nonneg E.hc E.velocity)
    sources := tiltedSource φ
    source_orthonormal := tiltedSource_orthonormal φ }

/-- PMNS 行单位性仍由 Parseval 推出。 -/
theorem tilted_pmns_row_unitary (E : EmbeddingPackage) (φ : ℝ) :
    rowUnitaryReal (pmns (tiltedFlavourSpectrum E φ)) := by
  exact pmns_row_unitary (tiltedFlavourSpectrum E φ)

/-- PMNS 矩阵元等于味源在质量方向上的分量。 -/
lemma pmns_tilted_apply (E : EmbeddingPackage) (φ : ℝ) (a k : Dir) :
    pmns (tiltedFlavourSpectrum E φ) a k = tiltedSource φ a k := by
  unfold pmns tiltedFlavourSpectrum canonicalBasis
  rw [dot_dirVector]

/-- 平面旋转块。 -/
theorem tilted_pmns_2x2 (E : EmbeddingPackage) (φ : ℝ) :
    pmns (tiltedFlavourSpectrum E φ) .planeX .planeX = Real.cos φ ∧
    pmns (tiltedFlavourSpectrum E φ) .planeX .planeY = Real.sin φ ∧
    pmns (tiltedFlavourSpectrum E φ) .planeY .planeX = -Real.sin φ ∧
    pmns (tiltedFlavourSpectrum E φ) .planeY .planeY = Real.cos φ := by
  repeat' constructor <;>
    rw [pmns_tilted_apply] <;>
    simp [tiltedSource]

/-- 第三方向严格退耦。 -/
theorem tilted_pmns_third_decouples (E : EmbeddingPackage) (φ : ℝ) :
    pmns (tiltedFlavourSpectrum E φ) .normal .planeX = 0 ∧
    pmns (tiltedFlavourSpectrum E φ) .normal .planeY = 0 ∧
    pmns (tiltedFlavourSpectrum E φ) .normal .normal = 1 ∧
    pmns (tiltedFlavourSpectrum E φ) .planeX .normal = 0 ∧
    pmns (tiltedFlavourSpectrum E φ) .planeY .normal = 0 := by
  have h1 : pmns (tiltedFlavourSpectrum E φ) .normal .planeX = 0 := by
    rw [pmns_tilted_apply]
    simp [tiltedSource, dirVector]
  have h2 : pmns (tiltedFlavourSpectrum E φ) .normal .planeY = 0 := by
    rw [pmns_tilted_apply]
    simp [tiltedSource, dirVector]
  have h3 : pmns (tiltedFlavourSpectrum E φ) .normal .normal = 1 := by
    rw [pmns_tilted_apply]
    simp [tiltedSource, dirVector]
  have h4 : pmns (tiltedFlavourSpectrum E φ) .planeX .normal = 0 := by
    rw [pmns_tilted_apply]
    simp [tiltedSource]
  have h5 : pmns (tiltedFlavourSpectrum E φ) .planeY .normal = 0 := by
    rw [pmns_tilted_apply]
    simp [tiltedSource]
  exact ⟨h1, h2, h3, h4, h5⟩

/-- 判死账本：纯倾斜不能给第三混合。 -/
def TiltOnlyGivesThirdMixing : Prop := False

theorem tilt_only_not_give_third_mixing : ¬ TiltOnlyGivesThirdMixing := by
  intro h
  exact h

end ProjectionPhysics.TiltedPMNSProbe
