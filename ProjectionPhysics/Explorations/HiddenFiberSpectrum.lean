-- ProjectionPhysics — HiddenFiberSpectrum：从隐纤维谱生成味基与质量基
--
-- 本模块不写死 Fin 3。味指标 α 与质量谱指标 κ 都是抽象有限类型，
-- 应当由隐纤维谱本身决定。这里形式化的是方法与前提：
--   1. 隐纤维不是静止标签，而是有内部振动幅度和频率平方；
--   2. 质量平方 = 频率平方 × 振动流强；
--   3. 谱基由正交归一的隐振动模给出；
--   4. 味态由“源耦合”向量给出，PMNS 是味态与谱模的重叠；
--   5. 若源向量也正交归一，则由 Parseval 恒等式推出 PMNS 行单位性。
--
-- 边界：本模块不证明为什么 α 的基数是 3；三味数量仍需从更具体的 Q_A 谱出发推出。

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace ProjectionPhysics.HiddenFiberSpectrum

open scoped BigOperators

/-- 抽象隐纤维内部空间上的实向量。 -/
abbrev HiddenVector (ι : Type) := ι → ℝ

/-- 内积的实骨架。 -/
def dot [Fintype ι] (u v : HiddenVector ι) : ℝ :=
  ∑ i : ι, u i * v i

/-- 流强 / 范数平方。 -/
def normSq [Fintype ι] (u : HiddenVector ι) : ℝ :=
  ∑ i : ι, (u i) ^ 2

theorem normSq_nonneg [Fintype ι] (u : HiddenVector ι) : 0 ≤ normSq u := by
  unfold normSq
  exact Finset.sum_nonneg (fun i hi => sq_nonneg (u i))

/-- 反向隐向量。 -/
def reverseVector (u : HiddenVector ι) : HiddenVector ι :=
  fun i => -u i

theorem normSq_reverse [Fintype ι] (u : HiddenVector ι) :
    normSq (reverseVector u) = normSq u := by
  unfold normSq reverseVector
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- 单个隐纤维振动：内部运动没有静止下来。 -/
structure HiddenVibration (ι : Type) [Fintype ι] where
  amplitude : HiddenVector ι
  freqSq : ℝ
  freqSq_nonneg : 0 ≤ freqSq
  nonzero : ∃ i : ι, amplitude i ≠ 0

/-- 振动质量平方：频率平方 × 内部流强。 -/
def vibrationMassSq [Fintype ι] (v : HiddenVibration ι) : ℝ :=
  v.freqSq * normSq v.amplitude

theorem vibrationMassSq_nonneg [Fintype ι] (v : HiddenVibration ι) :
    0 ≤ vibrationMassSq v := by
  unfold vibrationMassSq
  exact mul_nonneg v.freqSq_nonneg (normSq_nonneg v.amplitude)

/-- 反向振动：幅度反号，频率平方不变，质量平方不变。 -/
def reverseVibration [Fintype ι] (v : HiddenVibration ι) : HiddenVibration ι :=
  { amplitude := reverseVector v.amplitude
    freqSq := v.freqSq
    freqSq_nonneg := v.freqSq_nonneg
    nonzero := by
      rcases v.nonzero with ⟨i, hi⟩
      exact ⟨i, by simpa [reverseVector] using neg_ne_zero.mpr hi⟩ }

theorem reverseVibration_mass [Fintype ι] (v : HiddenVibration ι) :
    vibrationMassSq (reverseVibration v) = vibrationMassSq v := by
  unfold vibrationMassSq reverseVibration
  rw [normSq_reverse]

/-- 谱基：正交归一隐振动模 + Parseval 完备性。 -/
structure SpectralBasis (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq κ] where
  modes : κ → HiddenVector ι
  eigenvalues : κ → ℝ
  eigenvalue_nonneg : ∀ k, 0 ≤ eigenvalues k
  orthonormal : ∀ k l, dot (modes k) (modes l) = if k = l then 1 else 0
  parseval : ∀ u v : HiddenVector ι,
      dot u v = ∑ k : κ, dot u (modes k) * dot v (modes k)

/-- 第 k 个质量模的质量平方。 -/
def modeMassSq [Fintype ι] [Fintype κ] [DecidableEq κ]
    (B : SpectralBasis ι κ) (k : κ) : ℝ :=
  B.eigenvalues k * normSq (B.modes k)

theorem modeMassSq_nonneg [Fintype ι] [Fintype κ] [DecidableEq κ]
    (B : SpectralBasis ι κ) (k : κ) : 0 ≤ modeMassSq B k := by
  unfold modeMassSq
  exact mul_nonneg (B.eigenvalue_nonneg k) (normSq_nonneg (B.modes k))

/-- 味谱：味态由源耦合向量给出，不预设数量为 3。 -/
structure FlavourSpectrum (ι α κ : Type)
    [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α] where
  basis : SpectralBasis ι κ
  sources : α → HiddenVector ι
  source_orthonormal : ∀ a b, dot (sources a) (sources b) = if a = b then 1 else 0

/-- PMNS 作为味源与质量谱模的重叠矩阵。 -/
def pmns [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α]
    (F : FlavourSpectrum ι α κ) : α → κ → ℝ :=
  fun a k => dot (F.sources a) (F.basis.modes k)

/-- 实骨架行单位性。 -/
def rowUnitaryReal [Fintype κ] [Fintype α] [DecidableEq α]
    (U : α → κ → ℝ) : Prop :=
  ∀ a b : α, ∑ k : κ, U a k * U b k = if a = b then 1 else 0

/-- 由 Parseval 与源正交性推出 PMNS 行单位性。 -/
theorem pmns_row_unitary [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α]
    (F : FlavourSpectrum ι α κ) : rowUnitaryReal (pmns F) := by
  intro a b
  unfold pmns
  calc
    (∑ k : κ, dot (F.sources a) (F.basis.modes k) *
        dot (F.sources b) (F.basis.modes k))
        = dot (F.sources a) (F.sources b) := by
            exact (F.basis.parseval (F.sources a) (F.sources b)).symm
    _ = if a = b then 1 else 0 := F.source_orthonormal a b

/-- 三味不是本模块前提：若要得到 α ≃ Fin 3，需要额外的谱简并定理。 -/
def ThreeFlavoursFromSpectrum : Prop := False

theorem three_flavours_not_assumed : ¬ ThreeFlavoursFromSpectrum := by
  intro h
  exact h

end ProjectionPhysics.HiddenFiberSpectrum
