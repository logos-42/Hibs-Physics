-- ProjectionPhysics — QAWeightDerivation：从 Q_A 方差推导方向权重（或判死）
--
-- 目标：检验 CompactFiberSpectrumValidation 中的权重 w_x,w_y,w_z 是否能从 Q_A 本身推出。
--
-- 结论：
--   · 对任意零均值非零方向 v，QA(v)=‖v‖²；
--   · 归一化方向权重 QA(v)/‖v‖² = 1；
--   · 因此三个方向权重必然相等；
--   · 质量比分母 w_z−w_x = 0，不能由纯 Q_A 方差产生质量劈裂。
--
-- 这不是失败，而是干净判死：若需要 0.03 级别的质量比，必须新增
-- “各向异性度量/方向二次型”作为新本体前提，不能继续从同一个 Q_A 偷出权重。

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

import ProjectionPhysics.Explorations.FlowDynamicsSpectrum
import ProjectionPhysics.Explorations.HiddenFiberSpectrum
import ProjectionPhysics.Explorations.CompactFiberSpectrumValidation

namespace ProjectionPhysics.QAWeightDerivation

open scoped BigOperators
open ProjectionPhysics
open ProjectionPhysics.FlowDynamicsSpectrum
open ProjectionPhysics.HiddenFiberSpectrum
open ProjectionPhysics.CompactFiberSpectrumValidation

variable {n : ℕ} [NeZero n]

/-- 一个 Q_A 方向：零均值且非零。 -/
structure QADirection (n : ℕ) [NeZero n] where
  vec : FlowVec n
  sum_zero : (∑ i : Fin n, vec i) = 0
  nonzero : ∃ i : Fin n, vec i ≠ 0

lemma mean_eq_zero_of_sum_zero {v : FlowVec n} (hv : (∑ i : Fin n, v i) = 0) :
    mean v = 0 := by
  unfold mean
  rw [hv]
  simp

theorem centered_eq_self_of_sum_zero {v : FlowVec n} (hv : (∑ i : Fin n, v i) = 0) :
    centered v = v := by
  funext i
  unfold centered
  rw [mean_eq_zero_of_sum_zero hv]
  ring

theorem QA_eq_normSq_of_sum_zero {v : FlowVec n} (hv : (∑ i : Fin n, v i) = 0) :
    QA v = normSq v := by
  unfold QA normSq
  have hc := centered_eq_self_of_sum_zero hv
  rw [hc]

omit [NeZero n] in
lemma normSq_pos_of_nonzero {v : FlowVec n} (hv : ∃ i : Fin n, v i ≠ 0) :
    0 < normSq v := by
  rcases hv with ⟨i, hi⟩
  have hterm : 0 < (v i) ^ 2 := sq_pos_of_ne_zero hi
  have hle : (v i) ^ 2 ≤ normSq v := by
    unfold normSq
    exact Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
  exact lt_of_lt_of_le hterm hle

/-- 由 Q_A 给出的归一化方向权重。 -/
noncomputable def qaDirectionWeight (d : QADirection n) : ℝ :=
  QA d.vec / normSq d.vec

theorem qaDirectionWeight_eq_one (d : QADirection n) : qaDirectionWeight d = 1 := by
  unfold qaDirectionWeight
  rw [QA_eq_normSq_of_sum_zero d.sum_zero]
  have hpos : 0 < normSq d.vec := normSq_pos_of_nonzero d.nonzero
  field_simp [ne_of_gt hpos]

/-- 三个 Q_A 方向。 -/
structure ThreeQADirections (n : ℕ) [NeZero n] where
  dx : QADirection n
  dy : QADirection n
  dz : QADirection n

/-- 从 Q_A 三个方向得到 spectrum validation 中的权重。 -/
noncomputable def weightsFromQA (T : ThreeQADirections n) : ThreeDirectionWeights :=
  { wx := qaDirectionWeight T.dx
    wy := qaDirectionWeight T.dy
    wz := qaDirectionWeight T.dz }

theorem weightsFromQA_all_one (T : ThreeQADirections n) :
    (weightsFromQA T).wx = 1 ∧ (weightsFromQA T).wy = 1 ∧ (weightsFromQA T).wz = 1 := by
  constructor
  · unfold weightsFromQA
    exact qaDirectionWeight_eq_one T.dx
  constructor
  · unfold weightsFromQA
    exact qaDirectionWeight_eq_one T.dy
  · unfold weightsFromQA
    exact qaDirectionWeight_eq_one T.dz

theorem weightsFromQA_denominator_zero (T : ThreeQADirections n) :
    (weightsFromQA T).wz - (weightsFromQA T).wx = 0 := by
  have h := weightsFromQA_all_one T
  rcases h with ⟨hx, hy, hz⟩
  rw [hz, hx]
  ring

theorem weightsFromQA_no_mass_splitting (T : ThreeQADirections n) (l : TwoLevelSpectrum) :
    energyZ (weightsFromQA T) l = energyX (weightsFromQA T) l := by
  have hden := weightsFromQA_denominator_zero T
  unfold energyX energyZ
  have hx : (weightsFromQA T).wx = (weightsFromQA T).wz := by linarith
  rw [hx]
  ring

/-- 判死账本：各向异性权重不能由纯 Q_A 方差推出。 -/
def AnisotropicWeightsFromPlainQA : Prop := False

theorem anisotropic_weights_not_from_plain_QA : ¬ AnisotropicWeightsFromPlainQA := by
  intro h
  exact h

end ProjectionPhysics.QAWeightDerivation
