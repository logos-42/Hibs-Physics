-- ProjectionPhysics — HiddenSourceCoupling：从隐源投影构造味源基
--
-- 源头问题：PMNS 的 source_α 不再作为裸输入，而由隐流源 h_α(i)
-- 在三个结构方向 planeX / planeY / normal 上的投影得到。
--
-- 输入不是新本体：
--   · 隐流分量 h_α : Fin n → ℝ（已有 HiddenCycle）；
--   · 方向投影 dir : Fin n → PlaneNormalDirection（已有结构方向）；
--   · 要求投影后的三个向量正交归一。
--
-- 已证：
--   1. 投影源正交归一 ⇒ 生成 FullOrientation；
--   2. PMNS 行单位性由 Parseval 推出；
--   3. 3-4-5 隐流源给 normal-plane 非零混合。
--
-- 边界：未推出真实隐藏流 h_α 的具体值、PMNS 角数值、CP 或弱手征。

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

import ProjectionPhysics.Explorations.NeutralHiddenOscillation
import ProjectionPhysics.Explorations.FullOrientationMixing

namespace ProjectionPhysics.HiddenSourceCoupling

open ProjectionPhysics
open ProjectionPhysics.HiddenFiberSpectrum
open ProjectionPhysics.PlaneNormalLadder
open ProjectionPhysics.HalfModeThreeEmbedding
open ProjectionPhysics.FullOrientationMixing
open ProjectionPhysics.NeutralHiddenOscillation

abbrev Dir := PlaneNormalDirection
abbrev DirVector := ProjectionPhysics.HiddenFiberSpectrum.HiddenVector Dir

/-- 把隐流分量投影到三个结构方向。 -/
def projectCycle {n : ℕ} (dir : Fin n → Dir) (h : HiddenCycle n) : DirVector :=
  fun d => ∑ i : Fin n, if dir i = d then h i else 0

lemma projectCycle_reverse {n : ℕ} (dir : Fin n → Dir) (h : HiddenCycle n) :
    projectCycle dir (reverseCycle h) = fun d => -projectCycle dir h d := by
  funext d
  unfold projectCycle reverseCycle
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hdir : dir i = d <;> simp [hdir]

/-- 隐源耦合数据：三方向投影已经正交归一。 -/
structure HiddenSourceData (n : ℕ) where
  dir : Fin n → Dir
  cycles : Dir → HiddenCycle n
  projection_orthonormal : ∀ a b : Dir,
    dot (projectCycle dir (cycles a)) (projectCycle dir (cycles b)) =
      if a = b then 1 else 0

/-- 由隐源投影得到完整取向。 -/
noncomputable def fullOrientationOf (S : HiddenSourceData n) : FullOrientation :=
  { sources := fun a => projectCycle S.dir (S.cycles a)
    source_orthonormal := S.projection_orthonormal }

/-- PMNS 矩阵元就是隐源在质量方向上的投影。 -/
theorem hiddenSource_pmns_apply (E : EmbeddingPackage) (S : HiddenSourceData n)
    (a k : Dir) :
    pmns (fullFlavourSpectrum E (fullOrientationOf S)) a k =
      projectCycle S.dir (S.cycles a) k := by
  unfold fullOrientationOf
  rw [pmns_full_apply]

/-- PMNS 行单位性由 Parseval 推出。 -/
theorem hiddenSource_pmns_row_unitary (E : EmbeddingPackage) (S : HiddenSourceData n) :
    rowUnitaryReal (pmns (fullFlavourSpectrum E (fullOrientationOf S))) := by
  exact full_pmns_row_unitary E (fullOrientationOf S)

/-- 有限三方向编码：0→planeX, 1→planeY, 2→normal。 -/
def finDir (i : Fin 3) : Dir :=
  if i = 0 then .planeX else if i = 1 then .planeY else .normal

/-- 3-4-5 隐流源：每项都是已有 HiddenCycle。 -/
noncomputable def pythagoreanCycles : Dir → HiddenCycle 3
  | .planeX => fun i => if i = 0 then (3 / 5 : ℝ) else if i = 2 then (4 / 5 : ℝ) else 0
  | .planeY => fun i => if i = 1 then 1 else 0
  | .normal => fun i => if i = 0 then -(4 / 5 : ℝ) else if i = 2 then (3 / 5 : ℝ) else 0

lemma project_pythagorean (a d : Dir) :
    projectCycle finDir (pythagoreanCycles a) d = pythagoreanSources a d := by
  cases a <;> cases d <;>
    simp [projectCycle, finDir, pythagoreanCycles, pythagoreanSources, dirVector, Fin.sum_univ_three]

/-- 勾股隐源耦合：投影等于已有的 3-4-5 标准基。 -/
noncomputable def pythagoreanSourceCoupling : HiddenSourceData 3 :=
  { dir := finDir
    cycles := pythagoreanCycles
    projection_orthonormal := by
      intro a b
      rw [show projectCycle finDir (pythagoreanCycles a) = pythagoreanSources a by
        funext d
        exact project_pythagorean a d]
      rw [show projectCycle finDir (pythagoreanCycles b) = pythagoreanSources b by
        funext d
        exact project_pythagorean b d]
      exact pythagoreanSources_orthonormal a b }

/-- 隐源耦合给第三混合存在性。 -/
theorem hiddenSource_third_mixing (E : EmbeddingPackage) :
    pmns (fullFlavourSpectrum E (fullOrientationOf pythagoreanSourceCoupling)) .normal .planeX ≠ 0 ∧
    pmns (fullFlavourSpectrum E (fullOrientationOf pythagoreanSourceCoupling)) .planeX .normal ≠ 0 := by
  constructor
  · rw [hiddenSource_pmns_apply]
    change projectCycle finDir (pythagoreanCycles .normal) .planeX ≠ 0
    rw [project_pythagorean]
    simp [pythagoreanSources]
  · rw [hiddenSource_pmns_apply]
    change projectCycle finDir (pythagoreanCycles .planeX) .normal ≠ 0
    rw [project_pythagorean]
    simp [pythagoreanSources]

/-- 边界：真实隐流源与 PMNS 数值仍未推出。 -/
def HiddenSourceDerivesObservedPMNS : Prop := False

theorem hidden_source_not_derive_observed_pmns :
    ¬ HiddenSourceDerivesObservedPMNS := by
  intro h
  exact h

end ProjectionPhysics.HiddenSourceCoupling
