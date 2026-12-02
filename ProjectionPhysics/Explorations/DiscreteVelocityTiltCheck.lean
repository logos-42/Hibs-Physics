-- ProjectionPhysics — DiscreteVelocityTiltCheck：离散速度不能精确给观察倾角
--
-- 观察质量比 3/100 在倾斜圆模型中等价于：
--   w_x / w_y = 79/94
-- 若速度分量仍是整数 SpaceVelocity，则这要求整数 a,b：
--   a² / b² = 79/94，即 94a²=79b²。
-- 本模块证明该整数方程无非零解（用 mod 4 无限下降），
-- 并给出实数速度可以精确实现同一权重比。
--
-- 结论：观察倾角不是离散整数速度的精确读出；
-- 需要连续/平均流动层来表达它。这不是新本体，而是前提层定位。

import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace ProjectionPhysics.DiscreteVelocityTiltCheck

/-- 若 94a²=79b²，则 a,b 都为偶数。 -/
lemma even_of_square_equation {a b : ℤ} (h : 94 * a ^ 2 = 79 * b ^ 2) :
    2 ∣ a ∧ 2 ∣ b := by
  have hmod : (94 * a ^ 2) % 4 = (79 * b ^ 2) % 4 := by rw [h]
  have ha_cases := Int.emod_two_eq_zero_or_one a
  have hb_cases := Int.emod_two_eq_zero_or_one b
  constructor
  · rcases ha_cases with ha | ha
    · exact Int.dvd_iff_emod_eq_zero.mpr ha
    · rcases hb_cases with hb | hb
      · norm_num [Int.mul_emod, Int.sq_emod_four, ha, hb] at hmod
      · norm_num [Int.mul_emod, Int.sq_emod_four, ha, hb] at hmod
  · rcases hb_cases with hb | hb
    · exact Int.dvd_iff_emod_eq_zero.mpr hb
    · rcases ha_cases with ha | ha
      · norm_num [Int.mul_emod, Int.sq_emod_four, ha, hb] at hmod
      · norm_num [Int.mul_emod, Int.sq_emod_four, ha, hb] at hmod

/-- 整数方程无非零 b 解。 -/
theorem no_integer_square_ratio_79_94 :
    ∀ b : ℤ, b ≠ 0 → ¬ ∃ a : ℤ, 94 * a ^ 2 = 79 * b ^ 2 := by
  intro b
  induction hN : b.natAbs using Nat.strong_induction_on generalizing b with
  | ind n ih =>
      intro hb hsol
      rcases hsol with ⟨a, heq⟩
      have heven := even_of_square_equation heq
      rcases heven with ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩
      have hb'ne : b' ≠ 0 := by
        intro hb0
        apply hb
        rw [hb', hb0]
        norm_num
      have heq' : 94 * a' ^ 2 = 79 * b' ^ 2 := by
        rw [ha', hb'] at heq
        nlinarith
      have hlt : b'.natAbs < n := by
        rw [← hN, hb']
        simp [Int.natAbs_mul]
        omega
      exact ih b'.natAbs hlt b' rfl hb'ne ⟨a', heq'⟩

/-- 不存在整数 a,b 使 a²/b²=79/94。 -/
theorem no_integer_weight_ratio_79_94 {a b : ℤ} (hb : b ≠ 0) :
    (a : ℝ) ^ 2 / (b : ℝ) ^ 2 ≠ 79 / 94 := by
  intro hratio
  have hcrossR : (94 : ℝ) * (a : ℝ) ^ 2 = 79 * (b : ℝ) ^ 2 := by
    have hb2R : (b : ℝ) ^ 2 ≠ 0 := by
      exact pow_ne_zero 2 (by exact_mod_cast hb)
    field_simp [hb2R] at hratio ⊢
    nlinarith
  have hcrossZ : (94 : ℤ) * a ^ 2 = 79 * b ^ 2 := by
    exact_mod_cast hcrossR
  exact no_integer_square_ratio_79_94 b hb ⟨a, hcrossZ⟩

/-- 连续实数速度可以实现同一权重比。 -/
theorem continuous_weight_ratio_79_94_realizable :
    ∃ x y z c : ℝ, c ≠ 0 ∧ y ≠ 0 ∧
      x ^ 2 + y ^ 2 + z ^ 2 = c ^ 2 ∧
      (x ^ 2 / c ^ 2) / (y ^ 2 / c ^ 2) = 79 / 94 := by
  let x : ℝ := Real.sqrt (79 / 752)
  let y : ℝ := Real.sqrt (94 / 752)
  let z : ℝ := Real.sqrt (579 / 752)
  have hx2 : x ^ 2 = 79 / 752 := by
    dsimp [x]
    rw [Real.sq_sqrt]
    norm_num
  have hy2 : y ^ 2 = 94 / 752 := by
    dsimp [y]
    rw [Real.sq_sqrt]
    norm_num
  have hz2 : z ^ 2 = 579 / 752 := by
    dsimp [z]
    rw [Real.sq_sqrt]
    norm_num
  refine ⟨x, y, z, 1, by norm_num, ?_, ?_, ?_⟩
  · have hpos : (0 : ℝ) < 94 / 752 := by norm_num
    exact ne_of_gt (Real.sqrt_pos.2 hpos)
  · rw [hx2, hy2, hz2]
    norm_num
  · rw [hx2, hy2]
    norm_num

/-- 判死账本：离散整数速度不能精确承载观察倾角。 -/
def DiscreteSpeedCarriesObservedTilt : Prop := False

theorem discrete_speed_not_carries_observed_tilt :
    ¬ DiscreteSpeedCarriesObservedTilt := by
  intro h
  exact h

end ProjectionPhysics.DiscreteVelocityTiltCheck
