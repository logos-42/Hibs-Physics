-- ProjectionPhysics — PESHolographicSpacing：频率间隔律是层数截止的前提
--
-- 上一轮把 N 的来源压成截止参数 C。但本轮攻击一个隐含前提：
-- “有频率截止 C 就自动限制层数 N”。
--
-- 对连续实数频率，这是错的：任意有限 N 条严格递增频率都能塞进任意
-- 非零频带 (a,b)。因此单有截止不能给有限 C。
--
-- 只有额外要求离散频率槽（或最小间隔/倍频律）时，N 才受限。
-- 本模块证明：
--   1. 任意 N 都存在严格递增的 evenlySpacedLadder 落在任意 (a,b)；
--   2. 若 N 条频率必须落进 C 个有限槽，则 N≤C；
--   3. 加上符号型全息编码，则 L^d≤2^C。
--
-- 不证明自然存在离散频率槽、最小间隔律或倍频律。

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

import ProjectionPhysics.Explorations.PESHolographicCutoff

namespace ProjectionPhysics.PESHolographicSpacing

open ProjectionPhysics
open ProjectionPhysics.PESHolographicSignSource
open ProjectionPhysics.PESHolographicDepth
open ProjectionPhysics.PESHolographicCutoff

/-- 把 N 条频率等间距放进开区间 (a,b)：
    f(i)=a+((i+1)/(N+1))·(b−a)。 -/
noncomputable def evenlySpacedLadder (a b : ℝ) (_hab : a < b) (N : ℕ)
    (i : Fin N) : ℝ :=
  a + (((i.val + 1 : ℕ) : ℝ) / (((N + 1 : ℕ) : ℝ))) * (b - a)

/-- 等间距频率梯严格递增。 -/
theorem evenlySpacedLadder_strictMono {a b : ℝ} (hab : a < b) (N : ℕ) :
    StrictMono (evenlySpacedLadder a b hab N) := by
  intro i j hij
  unfold evenlySpacedLadder
  have hdenPos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hba : 0 < b - a := sub_pos.mpr hab
  have hijNat : i.val + 1 < j.val + 1 := Nat.succ_lt_succ hij
  have hijReal : ((i.val + 1 : ℕ) : ℝ) < ((j.val + 1 : ℕ) : ℝ) := by
    exact_mod_cast hijNat
  have hfrac :
      (((i.val + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) <
        (((j.val + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) :=
    div_lt_div_of_pos_right hijReal hdenPos
  have hprod := mul_lt_mul_of_pos_right hfrac hba
  linarith

/-- 等间距频率梯全部严格落在 (a,b)。 -/
theorem evenlySpacedLadder_bounds {a b : ℝ} (hab : a < b) (N : ℕ)
    (i : Fin N) :
    a < evenlySpacedLadder a b hab N i ∧
      evenlySpacedLadder a b hab N i < b := by
  unfold evenlySpacedLadder
  have hdenPos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hba : 0 < b - a := sub_pos.mpr hab
  constructor
  · have hnumPos : (0 : ℝ) < ((i.val + 1 : ℕ) : ℝ) := by positivity
    have hfracPos :
        0 < (((i.val + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) :=
      div_pos hnumPos hdenPos
    have hprodPos := mul_pos hfracPos hba
    linarith
  · have hilt : i.val + 1 < N + 1 := Nat.succ_lt_succ i.isLt
    have hiReal : ((i.val + 1 : ℕ) : ℝ) < ((N + 1 : ℕ) : ℝ) := by
      exact_mod_cast hilt
    have hfracLtOne :
        (((i.val + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) < 1 :=
      (div_lt_one hdenPos).2 hiReal
    have hprodLt := mul_lt_mul_of_pos_right hfracLtOne hba
    linarith

/-- 连续频率攻击：任意非零频带都能容纳任意有限层 N。 -/
theorem arbitrary_depth_fits_real_interval (a b : ℝ) (hab : a < b)
    (N : ℕ) :
    ∃ f : Fin N → ℝ,
      (∀ i, a < f i ∧ f i < b) ∧ StrictMono f := by
  refine ⟨evenlySpacedLadder a b hab N, ?_, ?_⟩
  · intro i
    exact evenlySpacedLadder_bounds hab N i
  · exact evenlySpacedLadder_strictMono hab N

/-- 因而连续截止本身不能推出有限层数上界 C：
    对任意 C，存在深度 C+1 的严格递增频率梯落在同一频带。 -/
theorem continuum_cutoff_does_not_bound_depth (a b : ℝ) (hab : a < b)
    (C : ℕ) :
    ∃ N > C, ∃ f : Fin N → ℝ,
      (∀ i, a < f i ∧ f i < b) ∧ StrictMono f := by
  refine ⟨C + 1, Nat.lt_succ_self C, ?_⟩
  exact arbitrary_depth_fits_real_interval a b hab (C + 1)

/-- 离散 C 个频率槽中的单射频率梯，深度不超过槽数。 -/
theorem finiteSlotDepth_le {N C : ℕ} (f : Fin N → Fin C)
    (hf : Function.Injective f) : N ≤ C := by
  have hcard := Fintype.card_le_of_injective f hf
  simpa using hcard

/-- 若 N 条频率必须落进 C 个离散槽，且存在符号型全息宇宙，
    则 L^d≤2^C。 -/
theorem finiteSlot_holographic_capacity_bound {L d N C : ℕ}
    (U : SignHolographicUniverse L d N)
    (f : Fin N → Fin C) (hf : Function.Injective f) :
    L ^ d ≤ 2 ^ C := by
  have hN : N ≤ C := finiteSlotDepth_le f hf
  exact cutoff_capacity_ge_universe U hN

/-- 具体判死：若只有 9 个频率槽，则 10 层符号全息模型不存在（也无 10^3 格全息）。 -/
theorem no_depth10_with_9_slots {L d : ℕ} {N : ℕ}
    (_U : SignHolographicUniverse L d N)
    (f : Fin N → Fin 9) (hf : Function.Injective f)
    (hN10 : 10 ≤ N) : False := by
  have hle : N ≤ 9 := finiteSlotDepth_le f hf
  omega

/-- 边界：本模块不证明自然频率离散、有最小间隔或满足倍频律。 -/
def EmpiricalFrequencySpacingLawExists : Prop := False

theorem empirical_spacing_law_not_asserted :
    ¬ EmpiricalFrequencySpacingLawExists := by
  intro h
  exact h

end ProjectionPhysics.PESHolographicSpacing
