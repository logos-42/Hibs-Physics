-- ProjectionPhysics — FullOrientationMixing：完整三方向取向给第三混合
--
-- 上一轮判死：纯平面倾斜只给二维旋转，第三方向严格退耦。
-- 本模块把味源基推广为完整三结构方向取向：
--   source_a = Σ_i R_ai e_i
-- 只要求 R 正交归一，不限制在 x/y 平面。
--
-- 已证：
--   1. 任意 FullOrientation 的 PMNS 行单位性由 Parseval 推出；
--   2. 平面倾斜是其特例，仍第三方向退耦；
--   3. 一个勾股取向 (3/5,4/5) 明确给 normal-plane 混合。
--
-- 边界：这是结构可能性证明，不是从动力学推出真实 PMNS 角；CP 仍需 holonomy。

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

import ProjectionPhysics.Explorations.HalfModeThreeEmbedding
import ProjectionPhysics.Explorations.TiltedPMNSProbe

namespace ProjectionPhysics.FullOrientationMixing

open ProjectionPhysics
open ProjectionPhysics.HiddenFiberSpectrum
open ProjectionPhysics.PlaneNormalLadder
open ProjectionPhysics.HalfModeThreeEmbedding
open ProjectionPhysics.TiltedPMNSProbe

abbrev Dir := PlaneNormalDirection
abbrev DirVector := ProjectionPhysics.HiddenFiberSpectrum.HiddenVector Dir

/-- 完整三方向味源取向：不再限制在 x/y 平面。 -/
structure FullOrientation where
  sources : Dir → DirVector
  source_orthonormal : ∀ a b : Dir,
    ProjectionPhysics.HiddenFiberSpectrum.dot (sources a) (sources b) =
      if a = b then 1 else 0

/-- 由嵌入包与完整取向生成味谱。 -/
noncomputable def fullFlavourSpectrum (E : EmbeddingPackage) (O : FullOrientation) :
    FlavourSpectrum Dir Dir Dir :=
  { basis := canonicalBasis (directionWeight E.hc E.velocity)
      (directionWeight_nonneg E.hc E.velocity)
    sources := O.sources
    source_orthonormal := O.source_orthonormal }

/-- PMNS 行单位性仍由 Parseval 推出。 -/
theorem full_pmns_row_unitary (E : EmbeddingPackage) (O : FullOrientation) :
    rowUnitaryReal (pmns (fullFlavourSpectrum E O)) := by
  exact pmns_row_unitary (fullFlavourSpectrum E O)

/-- PMNS 矩阵元等于味源分量。 -/
lemma pmns_full_apply (E : EmbeddingPackage) (O : FullOrientation) (a k : Dir) :
    pmns (fullFlavourSpectrum E O) a k = O.sources a k := by
  unfold pmns fullFlavourSpectrum canonicalBasis
  rw [dot_dirVector]

/-- 平面倾斜取向是 FullOrientation 的特例。 -/
noncomputable def tiltedOrientation (φ : ℝ) : FullOrientation :=
  { sources := tiltedSource φ
    source_orthonormal := tiltedSource_orthonormal φ }

/-- 平面倾斜特例仍第三方向退耦。 -/
theorem tiltedOrientation_third_decouples (E : EmbeddingPackage) (φ : ℝ) :
    pmns (fullFlavourSpectrum E (tiltedOrientation φ)) .normal .planeX = 0 ∧
    pmns (fullFlavourSpectrum E (tiltedOrientation φ)) .normal .planeY = 0 ∧
    pmns (fullFlavourSpectrum E (tiltedOrientation φ)) .planeX .normal = 0 ∧
    pmns (fullFlavourSpectrum E (tiltedOrientation φ)) .planeY .normal = 0 := by
  have h := tilted_pmns_third_decouples E φ
  have h1 : pmns (tiltedFlavourSpectrum E φ) .normal .planeX = 0 := h.1
  have h2 : pmns (tiltedFlavourSpectrum E φ) .normal .planeY = 0 := h.2.1
  have h4 : pmns (tiltedFlavourSpectrum E φ) .planeX .normal = 0 := h.2.2.2.1
  have h5 : pmns (tiltedFlavourSpectrum E φ) .planeY .normal = 0 := h.2.2.2.2
  simpa [tiltedOrientation, fullFlavourSpectrum, tiltedFlavourSpectrum] using
    ⟨h1, h2, h4, h5⟩

/-- 勾股取向：在 x-normal 平面内用 3-4-5 旋转。 -/
noncomputable def pythagoreanSources : Dir → DirVector
  | .planeX => fun d =>
      if d = .planeX then (3 / 5 : ℝ)
      else if d = .normal then (4 / 5 : ℝ)
      else 0
  | .planeY => dirVector .planeY
  | .normal => fun d =>
      if d = .planeX then -(4 / 5 : ℝ)
      else if d = .normal then (3 / 5 : ℝ)
      else 0

lemma pythagoreanSources_orthonormal :
    ∀ a b : Dir,
      ProjectionPhysics.HiddenFiberSpectrum.dot (pythagoreanSources a) (pythagoreanSources b) =
        if a = b then 1 else 0 := by
  intro a b
  cases a <;> cases b
  · rw [dot_eq_three]
    simp [pythagoreanSources]
    norm_num
  · rw [dot_eq_three]
    simp [pythagoreanSources, dirVector]
  · rw [dot_eq_three]
    simp [pythagoreanSources]
    norm_num
  · rw [dot_eq_three]
    simp [pythagoreanSources, dirVector]
  · rw [dot_eq_three]
    simp [pythagoreanSources, dirVector]
  · rw [dot_eq_three]
    simp [pythagoreanSources, dirVector]
  · rw [dot_eq_three]
    simp [pythagoreanSources]
    norm_num
  · rw [dot_eq_three]
    simp [pythagoreanSources, dirVector]
  · rw [dot_eq_three]
    simp [pythagoreanSources]
    norm_num

noncomputable def pythagoreanOrientation : FullOrientation :=
  { sources := pythagoreanSources
    source_orthonormal := pythagoreanSources_orthonormal }

/-- 勾股取向给出 PMNS 第三混合。 -/
theorem pythagorean_pmns_entries (E : EmbeddingPackage) :
    pmns (fullFlavourSpectrum E pythagoreanOrientation) .planeX .planeX = 3 / 5 ∧
    pmns (fullFlavourSpectrum E pythagoreanOrientation) .planeX .normal = 4 / 5 ∧
    pmns (fullFlavourSpectrum E pythagoreanOrientation) .normal .planeX = -(4 / 5) ∧
    pmns (fullFlavourSpectrum E pythagoreanOrientation) .normal .normal = 3 / 5 ∧
    pmns (fullFlavourSpectrum E pythagoreanOrientation) .planeY .planeY = 1 := by
  have h1 : pmns (fullFlavourSpectrum E pythagoreanOrientation) .planeX .planeX = 3 / 5 := by
    rw [pmns_full_apply]
    simp [pythagoreanOrientation, pythagoreanSources]
  have h2 : pmns (fullFlavourSpectrum E pythagoreanOrientation) .planeX .normal = 4 / 5 := by
    rw [pmns_full_apply]
    simp [pythagoreanOrientation, pythagoreanSources]
  have h3 : pmns (fullFlavourSpectrum E pythagoreanOrientation) .normal .planeX = -(4 / 5) := by
    rw [pmns_full_apply]
    simp [pythagoreanOrientation, pythagoreanSources]
  have h4 : pmns (fullFlavourSpectrum E pythagoreanOrientation) .normal .normal = 3 / 5 := by
    rw [pmns_full_apply]
    simp [pythagoreanOrientation, pythagoreanSources]
  have h5 : pmns (fullFlavourSpectrum E pythagoreanOrientation) .planeY .planeY = 1 := by
    rw [pmns_full_apply]
    simp [pythagoreanOrientation, pythagoreanSources, dirVector]
  exact ⟨h1, h2, h3, h4, h5⟩

/-- 存在完整取向使第三方向不再退耦。 -/
theorem full_orientation_gives_third_mixing (E : EmbeddingPackage) :
    ∃ O : FullOrientation,
      pmns (fullFlavourSpectrum E O) .normal .planeX ≠ 0 ∧
      pmns (fullFlavourSpectrum E O) .planeX .normal ≠ 0 := by
  refine ⟨pythagoreanOrientation, ?_, ?_⟩
  · rw [pmns_full_apply]
    simp [pythagoreanOrientation, pythagoreanSources]
  · rw [pmns_full_apply]
    simp [pythagoreanOrientation, pythagoreanSources]

/-- 边界：完整取向仍不推出真实混合角与 CP。 -/
def FullOrientationDerivesObservedPMNS : Prop := False

theorem full_orientation_not_derive_observed_pmns :
    ¬ FullOrientationDerivesObservedPMNS := by
  intro h
  exact h

end ProjectionPhysics.FullOrientationMixing
