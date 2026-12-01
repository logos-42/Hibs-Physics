-- ProjectionPhysics — NeutralHiddenOscillation：电中性隐纤维环流假设
--
-- leo（2026-12-01）假设的 Lean 重述：
--   · 散度方向产生电荷；
--   · 隐纤维内部振动/环流方向与散度方向不同，因而不产生电荷；
--   · 但该环流对空间流有非零流强，因此贡献质量；
--   · 环流取向可以作为 ν/ν̄ 的轻子号信号；
--   · 流动反向翻转取向，但不改变质量。
--
-- 本模块只做可证后果，不声称推出弱手征、PMNS、质量数值或截面。

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace ProjectionPhysics.NeutralHiddenOscillation

open scoped BigOperators

variable {n : ℕ} [NeZero n]

/-- 离散隐纤维环上的流分量。 -/
abbrev HiddenCycle (n : ℕ) := Fin n → ℝ

/-- 环上的下一点（mod n）。 -/
def next (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩

/-- 环上离散散度：相邻差分。 -/
def divCycle (h : HiddenCycle n) (i : Fin n) : ℝ :=
  h (next i) - h i

/-- 隐纤维环流无散度。 -/
def IsDivFree (h : HiddenCycle n) : Prop :=
  ∀ i : Fin n, divCycle h i = 0

/-- 环流总量，作为取向/轻子号的结构载体。 -/
noncomputable def circulation (h : HiddenCycle n) : ℝ :=
  ∑ i : Fin n, h i

/-- 隐纤维流强，作为质量平方的结构载体。 -/
noncomputable def hiddenMassSq (h : HiddenCycle n) : ℝ :=
  ∑ i : Fin n, (h i) ^ 2

/-- 环流反转：对应流动反向。 -/
def reverseCycle (h : HiddenCycle n) : HiddenCycle n :=
  fun i => -h i

theorem divCycle_reverse (h : HiddenCycle n) (i : Fin n) :
    divCycle (reverseCycle h) i = -divCycle h i := by
  unfold divCycle reverseCycle
  ring

theorem divFree_reverse_iff (h : HiddenCycle n) :
    IsDivFree (reverseCycle h) ↔ IsDivFree h := by
  constructor
  · intro hr i
    have hri := hr i
    rw [divCycle_reverse] at hri
    linarith
  · intro hfree i
    rw [divCycle_reverse, hfree i]
    norm_num

theorem circulation_reverse (h : HiddenCycle n) :
    circulation (reverseCycle h) = -circulation h := by
  unfold circulation reverseCycle
  rw [Finset.sum_neg_distrib]

theorem hiddenMassSq_reverse (h : HiddenCycle n) :
    hiddenMassSq (reverseCycle h) = hiddenMassSq h := by
  unfold hiddenMassSq reverseCycle
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem hiddenMassSq_nonneg (h : HiddenCycle n) : 0 ≤ hiddenMassSq h := by
  unfold hiddenMassSq
  exact Finset.sum_nonneg (fun i hi => sq_nonneg (h i))

/-- 常值隐环流：最小存在性见证。 -/
def constantCycle (c : ℝ) : HiddenCycle n := fun _ => c

theorem divCycle_constant (c : ℝ) (i : Fin n) : divCycle (constantCycle c) i = 0 := by
  unfold divCycle constantCycle
  ring

theorem circulation_constant (n : ℕ) [NeZero n] (c : ℝ) :
    circulation (constantCycle (n := n) c) = (n : ℝ) * c := by
  unfold circulation constantCycle
  simp [Finset.sum_const]

/-- 取向符号：正环流 +1，负环流 −1，零环流 0。 -/
noncomputable def orientationSign (x : ℝ) : ℤ :=
  if x > 0 then 1 else if x < 0 then -1 else 0

theorem orientationSign_neg {x : ℝ} (hx : x ≠ 0) :
    orientationSign (-x) = -orientationSign x := by
  by_cases hpos : x > 0
  · have hneg : -x < 0 := by linarith
    have hnpos : ¬ -x > 0 := by linarith
    simp [orientationSign, hpos, hneg, hnpos]
  · have hle : x ≤ 0 := le_of_not_gt hpos
    have hxneg : x < 0 := lt_of_le_of_ne hle hx
    have hposneg : -x > 0 := by linarith
    simp [orientationSign, hpos, hxneg, hposneg]

/-- 电中性隐纤维振子：无散度且环流非零。 -/
structure HiddenNeutrino (n : ℕ) [NeZero n] where
  hidden : HiddenCycle n
  divfree : IsDivFree hidden
  circulation_nonzero : circulation hidden ≠ 0

/-- 最小非空见证：常值 +1 隐环流。 -/
noncomputable def unitHiddenNeutrino : HiddenNeutrino n :=
  { hidden := constantCycle 1
    divfree := divCycle_constant 1
    circulation_nonzero := by
      rw [circulation_constant n 1]
      exact mul_ne_zero (by exact_mod_cast (NeZero.ne n)) (by norm_num) }

/-- 反中微子结构：反转隐纤维环流。 -/
def antiHiddenNeutrino (N : HiddenNeutrino n) : HiddenNeutrino n :=
  { hidden := reverseCycle N.hidden
    divfree := (divFree_reverse_iff N.hidden).2 N.divfree
    circulation_nonzero := by
      rw [circulation_reverse]
      exact neg_ne_zero.mpr N.circulation_nonzero }

/-- 隐纤维环流不产生电荷：散度严格为零。 -/
theorem hidden_neutral (N : HiddenNeutrino n) (i : Fin n) :
    divCycle N.hidden i = 0 :=
  N.divfree i

/-- 正反态同质量：质量平方由流强给出，反向不变。 -/
theorem anti_hidden_mass_sq (N : HiddenNeutrino n) :
    hiddenMassSq (antiHiddenNeutrino N).hidden = hiddenMassSq N.hidden := by
  unfold antiHiddenNeutrino
  exact hiddenMassSq_reverse N.hidden

/-- 正反态轻子号相反：取向符号在反向下变号。 -/
theorem anti_hidden_lepton_sign (N : HiddenNeutrino n) :
    orientationSign (circulation (antiHiddenNeutrino N).hidden) =
      -orientationSign (circulation N.hidden) := by
  unfold antiHiddenNeutrino
  rw [circulation_reverse]
  exact orientationSign_neg N.circulation_nonzero

/-- 质量平方非负。 -/
theorem hidden_neutrino_mass_nonneg (N : HiddenNeutrino n) :
    0 ≤ hiddenMassSq N.hidden :=
  hiddenMassSq_nonneg N.hidden

/-- 弱手征没有从该环流模型推出；显式留作边界。 -/
def WeakChiralityFromHiddenOrientation : Prop := False

theorem weak_chirality_not_from_hidden_orientation :
    ¬ WeakChiralityFromHiddenOrientation := by
  intro h
  exact h

end ProjectionPhysics.NeutralHiddenOscillation
