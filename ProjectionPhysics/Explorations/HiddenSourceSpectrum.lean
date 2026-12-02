-- ProjectionPhysics — HiddenSourceSpectrum：紧致隐纤维谱模读出隐源
--
-- 上层 HiddenSourceCoupling 仍把隐流 cycles 作为输入。
-- 本模块把隐源读出为谱模上的投影：
--   1. HiddenSourceSpectrum 复用 SpectralBasis 的正交归一与 Parseval 完备性；
--   2. 谱基向量经结构方向读出为 HiddenSourceData 3 所需的 cycles；
--   3. 谱正交归一 ⇒ 源投影正交归一；反向谱模给反向源；
--   4. 由 fullOrientationOf 生成 FullOrientation 与 PMNS 行单位性。
--
-- 边界：不推出真实 PMNS 角、CP 相位、弱手征或截面，也不引入新本体。

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

import ProjectionPhysics.Explorations.HiddenSourceCoupling
import ProjectionPhysics.Explorations.CompactHiddenFiberMode
import ProjectionPhysics.Explorations.FullOrientationMixing
import ProjectionPhysics.Explorations.PlaneNormalLadder
import ProjectionPhysics.Explorations.HiddenFiberSpectrum

namespace ProjectionPhysics.HiddenSourceSpectrum

open scoped BigOperators

open ProjectionPhysics
open ProjectionPhysics.HiddenFiberSpectrum
open ProjectionPhysics.HiddenSourceCoupling
open ProjectionPhysics.CompactHiddenFiberMode
open ProjectionPhysics.FullOrientationMixing
open ProjectionPhysics.PlaneNormalLadder
open ProjectionPhysics.NeutralHiddenOscillation

abbrev Dir := PlaneNormalDirection
abbrev DirVector := ProjectionPhysics.HiddenFiberSpectrum.HiddenVector Dir

/-- 紧致隐纤维谱模读出数据：谱基直接作为隐振动模式。 -/
structure HiddenSourceSpectrum (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq κ] where
  basis : SpectralBasis ι κ

/-- Dir 与 Fin 3 的显式结构等价。 -/
def finDirEquiv : Fin 3 ≃ Dir where
  toFun := finDir
  invFun := fun d => match d with
    | .planeX => 0
    | .planeY => 1
    | .normal => 2
  left_inv := by
    intro i
    fin_cases i <;> rfl
  right_inv := by
    intro d
    cases d <;> rfl

/-- 谱模作为 HiddenVibration：频率平方取谱特征值。 -/
def spectrumVibration {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (S : HiddenSourceSpectrum ι κ) (k : κ) : HiddenVibration ι :=
  { amplitude := S.basis.modes k
    freqSq := S.basis.eigenvalues k
    freqSq_nonneg := S.basis.eigenvalue_nonneg k
    nonzero := by
      by_contra h
      push Not at h
      have hdot : dot (S.basis.modes k) (S.basis.modes k) = 0 := by
        simp [dot, h]
      have horth := S.basis.orthonormal k k
      simp at horth
      rw [horth] at hdot
      norm_num at hdot }

/-- 反向谱模：取谱基向量的负向量，仍是一个谱振动。 -/
noncomputable def reverseSpectrumVibration {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (S : HiddenSourceSpectrum ι κ) (k : κ) : HiddenVibration ι :=
  reverseVibration (spectrumVibration S k)

/-- 反向谱模的幅度就是反向谱基向量。 -/
theorem reverseSpectrumVibration_amplitude {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (S : HiddenSourceSpectrum ι κ) (k : κ) :
    (reverseSpectrumVibration S k).amplitude = fun i => -(S.basis.modes k i) := by
  rfl

/-- 反向谱模不改变质量平方。 -/
theorem reverseSpectrumVibration_mass {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (S : HiddenSourceSpectrum ι κ) (k : κ) :
    vibrationMassSq (reverseSpectrumVibration S k) = vibrationMassSq (spectrumVibration S k) := by
  exact reverseVibration_mass (spectrumVibration S k)

/-- 半角紧致模的幅度作为谱读出向量。 -/
noncomputable def halfAngleAmplitude : Fin 1 → ℝ := (halfAngleCompactMode 1).amplitude

/-- 半角幅度非零。 -/
theorem halfAngleAmplitude_nonzero : ∃ i : Fin 1, halfAngleAmplitude i ≠ 0 := by
  exact (halfAngleCompactMode 1).nonzero

/-- 谱正交归一保证任意谱投影读出保持正交归一。 -/
theorem spectralProjection_orthonormal {ι κ α : Type}
    [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α]
    (S : HiddenSourceSpectrum ι κ) (r : α → κ) (hr : Function.Injective r) :
    ∀ a b : α, dot (S.basis.modes (r a)) (S.basis.modes (r b)) =
      if a = b then 1 else 0 := by
  intro a b
  rw [S.basis.orthonormal]
  by_cases hab : a = b
  · subst b
    simp
  · have hrab : r a ≠ r b := fun h => hab (hr h)
    simp [hab, hrab]

/-- 抽象谱读出：以 α 个谱模作为味源，PMNS 是谱基交叠。 -/
noncomputable def spectralFlavourSpectrum {ι κ α : Type}
    [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α]
    (S : HiddenSourceSpectrum ι κ) (r : α → κ) (hr : Function.Injective r) :
    FlavourSpectrum ι α κ :=
  { basis := S.basis
    sources := fun a => S.basis.modes (r a)
    source_orthonormal := spectralProjection_orthonormal S r hr }

/-- 由谱基生成的源投影满足 PMNS 行单位性。 -/
theorem spectralSource_pmns_row_unitary {ι κ α : Type}
    [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α]
    (S : HiddenSourceSpectrum ι κ) (r : α → κ) (hr : Function.Injective r) :
    rowUnitaryReal (pmns (spectralFlavourSpectrum S r hr)) := by
  exact pmns_row_unitary (spectralFlavourSpectrum S r hr)

/-- 把谱模坐标通过 ι ≃ Dir 搬到三结构方向。 -/
def spectralDirSources {ι κ : Type}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (S : HiddenSourceSpectrum ι κ) (r : Dir → κ) (e : ι ≃ Dir) : Dir → DirVector :=
  fun a d => S.basis.modes (r a) (e.symm d)

/-- 坐标搬家的内积不变性。 -/
lemma dot_equiv {ι : Type} [Fintype ι] (e : ι ≃ Dir) (u v : ι → ℝ) :
    dot (fun d : Dir => u (e.symm d)) (fun d : Dir => v (e.symm d)) = dot u v := by
  unfold dot
  let f : Dir → ι := e.symm
  have hsum : (Finset.univ.sum fun d : Dir => u (f d) * v (f d)) =
      Finset.univ.sum fun i : ι => u i * v i := by
    exact (Fintype.sum_equiv e (fun i => u i * v i) (fun d => u (e.symm d) * v (e.symm d)) (by
      intro i
      simp)).symm
  exact hsum

/-- 三向量读出继承正交归一。 -/
theorem spectralDirSources_orthonormal {ι κ : Type}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (S : HiddenSourceSpectrum ι κ) (r : Dir → κ) (hr : Function.Injective r)
    (e : ι ≃ Dir) :
    ∀ a b : Dir, dot (spectralDirSources S r e a) (spectralDirSources S r e b) =
      if a = b then 1 else 0 := by
  intro a b
  unfold spectralDirSources
  rw [dot_equiv]
  rw [S.basis.orthonormal]
  by_cases hab : a = b
  · subst b
    simp
  · have hrab : r a ≠ r b := fun h => hab (hr h)
    simp [hab, hrab]

/-- 由三方向谱读出构造完整取向。 -/
noncomputable def spectralOrientation {ι κ : Type}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (S : HiddenSourceSpectrum ι κ) (r : Dir → κ) (hr : Function.Injective r)
    (e : ι ≃ Dir) : FullOrientation :=
  { sources := spectralDirSources S r e
    source_orthonormal := spectralDirSources_orthonormal S r hr e }

/-- 谱读出经 fullOrientationOf 的同一构造得到 PMNS 行单位性。 -/
theorem spectralOrientation_row_unitary {ι κ : Type}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (S : HiddenSourceSpectrum ι κ) (r : Dir → κ) (hr : Function.Injective r)
    (e : ι ≃ Dir) (E : HalfModeThreeEmbedding.EmbeddingPackage) :
    rowUnitaryReal (pmns (fullFlavourSpectrum E (spectralOrientation S r hr e))) := by
  exact full_pmns_row_unitary E (spectralOrientation S r hr e)

/-- 从谱基到 HiddenSourceData 3 所需的 cycles：只把 Dir → κ 作为谱标签。 -/
def spectralCycles {ι κ : Type}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (S : HiddenSourceSpectrum ι κ) (r : Dir → κ) (e : ι ≃ Dir) : Dir → HiddenCycle 3 :=
  fun a i => S.basis.modes (r a) (e.symm (finDirEquiv i))

/-- cycles 投影到方向 d 等于谱读出源的第 d 分量。 -/
theorem project_spectralCycles {ι κ : Type}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (S : HiddenSourceSpectrum ι κ) (r : Dir → κ) (e : ι ≃ Dir) (a d : Dir) :
    projectCycle finDir (spectralCycles S r e a) d = spectralDirSources S r e a d := by
  classical
  unfold projectCycle spectralCycles spectralDirSources
  cases d <;> simp [finDir, finDirEquiv, Fin.sum_univ_three]

/-- 谱投影变为 HiddenSourceData 3 的正交归一源。 -/
theorem spectralCycles_orthonormal {ι κ : Type}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (S : HiddenSourceSpectrum ι κ) (r : Dir → κ) (hr : Function.Injective r)
    (e : ι ≃ Dir) :
    ∀ a b : Dir, dot (projectCycle finDir (spectralCycles S r e a))
      (projectCycle finDir (spectralCycles S r e b)) = if a = b then 1 else 0 := by
  intro a b
  have ha : projectCycle finDir (spectralCycles S r e a) = spectralDirSources S r e a := by
    funext d
    exact project_spectralCycles S r e a d
  have hb : projectCycle finDir (spectralCycles S r e b) = spectralDirSources S r e b := by
    funext d
    exact project_spectralCycles S r e b d
  rw [ha, hb]
  exact spectralDirSources_orthonormal S r hr e a b

/-- 从谱基构造 HiddenSourceData 3：cycles 不是外部输入，而是谱读出。 -/
noncomputable def spectralSourceData {ι κ : Type}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (S : HiddenSourceSpectrum ι κ) (r : Dir → κ) (hr : Function.Injective r)
    (e : ι ≃ Dir) : HiddenSourceData 3 :=
  { dir := finDir
    cycles := spectralCycles S r e
    projection_orthonormal := spectralCycles_orthonormal S r hr e }

/-- HiddenSourceData 3 的源投影与谱读出逐点相同。 -/
theorem spectralSourceData_sources {ι κ : Type}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (S : HiddenSourceSpectrum ι κ) (r : Dir → κ) (hr : Function.Injective r)
    (e : ι ≃ Dir) :
    (fullOrientationOf (spectralSourceData S r hr e)).sources = spectralDirSources S r e := by
  change (fun a : Dir => projectCycle finDir (spectralCycles S r e a)) = spectralDirSources S r e
  funext a d
  exact project_spectralCycles S r e a d

/-- HiddenSourceData 3 的取向等于直接谱取向。 -/
theorem fullOrientationOf_spectralSourceData {ι κ : Type}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (S : HiddenSourceSpectrum ι κ) (r : Dir → κ) (hr : Function.Injective r)
    (e : ι ≃ Dir) :
    fullOrientationOf (spectralSourceData S r hr e) = spectralOrientation S r hr e := by
  unfold fullOrientationOf spectralOrientation
  congr 1
  exact spectralSourceData_sources S r hr e

/-- 由 fullOrientationOf 生成 PMNS 行单位性。 -/
theorem spectralSourceData_row_unitary {ι κ : Type}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (S : HiddenSourceSpectrum ι κ) (r : Dir → κ) (hr : Function.Injective r)
    (e : ι ≃ Dir) (E : HalfModeThreeEmbedding.EmbeddingPackage) :
    rowUnitaryReal (pmns (fullFlavourSpectrum E (fullOrientationOf (spectralSourceData S r hr e)))) := by
  rw [fullOrientationOf_spectralSourceData S r hr e]
  exact spectralOrientation_row_unitary S r hr e E

/-- 反向谱模给反向谱读出源。 -/
theorem reverseSpectrum_source {ι κ : Type}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (S : HiddenSourceSpectrum ι κ) (r : Dir → κ) (a : Dir) :
    (reverseVibration (spectrumVibration S (r a))).amplitude = fun i => -(S.basis.modes (r a) i) := by
  rfl

end ProjectionPhysics.HiddenSourceSpectrum
