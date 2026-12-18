-- ProjectionPhysics — BlackHolePhaseCore：奇点发散与有限相位核心截断
--
-- 承接 BlackHoleDerivation：
--   v_esc² = 2GM/r，r_s = 2GM/c²，Z = 1 − r_s/r，w_out = c − v。
--
-- 本模块形式化“奇点问题”在相位振动口径下的干净部分：
--   1. 连续公式中 r→0 时 v_esc² 无上界，Z 无下界，w_out 无下界；
--   2. 若每个单位质量只有有限流势预算 E_tot，则 v²/2 ≤ E_tot 给 r ≥ GM/E_tot；
--      这把 r=0 的连续发散截断为有限相位核心；
--   3. 视界外 v²=v_esc² 且 v≥0 时，向外相位前缘 w_out>0；
--      视界内 w_out<0，故“利用黑洞”只能取外部旋转流、红移与单向信息边界。
--
-- 本模块只做代数/序关系，不证明真实量子引力或黑洞熵公式。

import Mathlib

import ProjectionPhysics.Explorations.BlackHoleDerivation

noncomputable section

namespace ProjectionPhysics.BlackHolePhaseCore

open ProjectionPhysics.BlackHoleDerivation

/-! ### PC1. 连续极限中的发散：奇点不是普通点 -/

theorem escapeSpeedSq_unbounded_near_zero {G M : ℝ}
    (hG : 0 < G) (hM : 0 < M) :
    ∀ B : ℝ, ∃ r : ℝ, 0 < r ∧ B < escapeSpeedSq G M r := by
  intro B
  let A : ℝ := 2 * G * M
  have hA : 0 < A := by
    dsimp [A]
    nlinarith [mul_pos hG hM]
  let r : ℝ := A / (|B| + 1)
  have hden : 0 < |B| + 1 := by
    have h := abs_nonneg B
    linarith
  have hr : 0 < r := div_pos hA hden
  refine ⟨r, hr, ?_⟩
  have hBabs : B ≤ |B| := le_abs_self B
  calc
    B < |B| + 1 := by linarith
    _ = escapeSpeedSq G M r := by
      unfold r A escapeSpeedSq
      field_simp [ne_of_gt hden, ne_of_gt hA]

theorem redshiftFactorSq_unbounded_below {G M c : ℝ}
    (hG : 0 < G) (hM : 0 < M) (hc : 0 < c) :
    ∀ B : ℝ, ∃ r : ℝ, 0 < r ∧ redshiftFactorSq G M c r < B := by
  intro B
  let rs : ℝ := horizonRadius G M c
  have hrs : 0 < rs := horizonRadius_pos hG hM hc
  let r : ℝ := rs / (|B| + 2)
  have hden : 0 < |B| + 2 := by
    have h := abs_nonneg B
    linarith
  have hr : 0 < r := div_pos hrs hden
  refine ⟨r, hr, ?_⟩
  have hrs' : horizonRadius G M c ≠ 0 := by
    simpa [rs] using (ne_of_gt hrs)
  have hcalc : redshiftFactorSq G M c r = 1 - (|B| + 2) := by
    unfold r
    unfold redshiftFactorSq
    field_simp [hrs', ne_of_gt hden]
    ring
  rw [hcalc]
  by_cases hB : 0 ≤ B
  · have habs : |B| = B := abs_of_nonneg hB
    rw [habs]
    linarith
  · have hBlt : B < 0 := lt_of_not_ge hB
    have habs : |B| = -B := abs_of_neg hBlt
    rw [habs]
    linarith

theorem outwardPhaseVelocity_unbounded_below (c : ℝ) :
    ∀ B : ℝ, ∃ v : ℝ, outwardPhaseVelocity v c < B := by
  intro B
  refine ⟨c + |B| + 1, ?_⟩
  unfold outwardPhaseVelocity
  by_cases hB : 0 ≤ B
  · have habs : |B| = B := abs_of_nonneg hB
    rw [habs]
    linarith
  · have hBlt : B < 0 := lt_of_not_ge hB
    have habs : |B| = -B := abs_of_neg hBlt
    rw [habs]
    linarith

/-! ### PC2. 有限流势预算给出正半径截断 -/

theorem radius_ge_of_flow_budget {G M E_tot r : ℝ}
    (_hG : 0 < G) (_hM : 0 < M) (hE : 0 < E_tot) (hr : 0 < r)
    (hcap : escapeSpeedSq G M r ≤ 2 * E_tot) :
    G * M / E_tot ≤ r := by
  unfold escapeSpeedSq at hcap
  field_simp [ne_of_gt hr] at hcap
  field_simp [ne_of_gt hE]
  nlinarith

/-! ### PC3. 视界外仍有向外相位前缘 -/

theorem outside_horizon_iff_escapeSpeedSq_lt {G M c r : ℝ}
    (_hG : 0 < G) (_hM : 0 < M) (hc : 0 < c) (hr : 0 < r) :
    horizonRadius G M c < r ↔ escapeSpeedSq G M r < c ^ 2 := by
  constructor
  · intro hout
    have hc2pos : 0 < c ^ 2 := sq_pos_of_ne_zero (ne_of_gt hc)
    have hmul0 := mul_lt_mul_of_pos_right hout hc2pos
    unfold horizonRadius at hmul0
    field_simp [ne_of_gt hc] at hmul0
    unfold escapeSpeedSq
    field_simp [ne_of_gt hr]
    nlinarith
  · intro hlt
    unfold escapeSpeedSq at hlt
    field_simp [ne_of_gt hr] at hlt
    unfold horizonRadius
    field_simp [ne_of_gt hc]
    nlinarith

theorem outwardPhaseVelocity_pos_of_outside {G M c r v : ℝ}
    (_hG : 0 < G) (_hM : 0 < M) (hc : 0 < c) (hr : 0 < r)
    (hv_nonneg : 0 ≤ v) (hv2 : v ^ 2 = escapeSpeedSq G M r)
    (hout : horizonRadius G M c < r) :
    0 < outwardPhaseVelocity v c := by
  have hlt : escapeSpeedSq G M r < c ^ 2 :=
    (outside_horizon_iff_escapeSpeedSq_lt _hG _hM hc hr).mp hout
  rw [← hv2] at hlt
  have habs : |v| < |c| := sq_lt_sq.mp hlt
  have hvabs : |v| = v := abs_of_nonneg hv_nonneg
  have hcabs : |c| = c := abs_of_pos hc
  rw [hvabs, hcabs] at habs
  unfold outwardPhaseVelocity
  linarith

end ProjectionPhysics.BlackHolePhaseCore
