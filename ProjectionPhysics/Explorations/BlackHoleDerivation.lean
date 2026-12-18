-- ProjectionPhysics — BlackHoleDerivation：在相位振动/空间流口径下推导黑洞结构
--
-- 主线口径：
--   1. 引力 = 空间流动非均匀性，弱场势 Φ = v²/2（SpaceGravity）。
--   2. 牛顿势 Φ_N = GM/r；在黑洞尺度把两者接上，得到逃逸速度平方 v_esc² = 2GM/r。
--   3. 视界 = 空间流速度达到光速：v = c ⟹ v_esc² = c² ⟹ r = 2GM/c²。
--   4. 红移因子平方 g_tt = 1 − 2Φ/c² = 1 − r_s/r，在视界归零。
--   5. 向外相位前缘速度 w_out = c − v；视界冻结、内部反向、外部可出。
--   6. SLS2 口径下光子随空间流，自由光子本来就没有逆流模式；w_out 是相位前缘读出，
--      其冻结与“随流光子无法逃逸”是同一视界条件的两种表述。
--
-- 本模块只做代数与序关系推导，不引入曲率张量或场方程。

import Mathlib

noncomputable section

namespace ProjectionPhysics.BlackHoleDerivation

/-- 逃逸速度平方：v_esc² = 2GM/r（r>0）。 -/
def escapeSpeedSq (G M r : ℝ) : ℝ :=
  2 * G * M / r

/-- 牛顿引力势的大小：Φ_N = GM/r。 -/
def newtonPotential (G M r : ℝ) : ℝ :=
  G * M / r

/-- 空间流势：Φ_flow = v²/2（SpaceGravity 的弱场匹配）。 -/
def flowPotential (v : ℝ) : ℝ :=
  v ^ 2 / 2

/-- Schwarzschild 半径：r_s = 2GM/c²。 -/
def horizonRadius (G M c : ℝ) : ℝ :=
  2 * G * M / c ^ 2

/-- 红移因子平方：1 − r_s/r = 1 − 2Φ/c²。 -/
def redshiftFactorSq (G M c r : ℝ) : ℝ :=
  1 - horizonRadius G M c / r

/-- 向外相位前缘相对坐标速度：w_out = c − v（v 为内向空间流速度）。 -/
def outwardPhaseVelocity (v c : ℝ) : ℝ :=
  c - v

/-! ### BD1. 逃逸速度与牛顿势 -/

theorem escapeSpeedSq_eq_twice_newtonPotential (G M r : ℝ) :
    escapeSpeedSq G M r = 2 * newtonPotential G M r := by
  unfold escapeSpeedSq newtonPotential
  ring

theorem flowPotential_eq_newtonPotential_of_sq
    (G M r v : ℝ) (hv : v ^ 2 = escapeSpeedSq G M r) :
    flowPotential v = newtonPotential G M r := by
  unfold flowPotential
  rw [hv, escapeSpeedSq]
  ring

theorem horizonRadius_pos {G M c : ℝ} (hG : 0 < G) (hM : 0 < M) (hc : 0 < c) :
    0 < horizonRadius G M c := by
  unfold horizonRadius
  have hnum : 0 < 2 * G * M := by positivity
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero (ne_of_gt hc)
  exact div_pos hnum hc2

/-! ### BD2. 视界半径：r_s = 2GM/c² -/

theorem escapeSpeedSq_at_horizon {G M c : ℝ}
    (hG : 0 < G) (hM : 0 < M) (hc : 0 < c) :
    escapeSpeedSq G M (horizonRadius G M c) = c ^ 2 := by
  have hr : horizonRadius G M c ≠ 0 :=
    ne_of_gt (horizonRadius_pos hG hM hc)
  unfold escapeSpeedSq horizonRadius
  field_simp [hr, ne_of_gt hc]
  ring

theorem escapeSpeedSq_eq_c_sq_iff_radius_eq {G M c r : ℝ}
    (hG : 0 < G) (hM : 0 < M) (hc : 0 < c) (hr : 0 < r) :
    escapeSpeedSq G M r = c ^ 2 ↔ r = horizonRadius G M c := by
  constructor
  · intro h
    unfold escapeSpeedSq at h
    field_simp [ne_of_gt hr] at h
    unfold horizonRadius
    field_simp [ne_of_gt hc]
    nlinarith
  · intro h
    rw [h]
    exact escapeSpeedSq_at_horizon hG hM hc

theorem inside_horizon_iff_escapeSpeedSq_gt {G M c r : ℝ}
    (hG : 0 < G) (hM : 0 < M) (hc : 0 < c) (hr : 0 < r) :
    r < horizonRadius G M c ↔ c ^ 2 < escapeSpeedSq G M r := by
  constructor
  · intro hlt
    have hc2pos : 0 < c ^ 2 := sq_pos_of_ne_zero (ne_of_gt hc)
    have hmul0 := mul_lt_mul_of_pos_right hlt hc2pos
    have hmul : r * c ^ 2 < 2 * G * M := by
      unfold horizonRadius at hmul0
      field_simp [ne_of_gt hc] at hmul0
      nlinarith
    unfold escapeSpeedSq
    field_simp [ne_of_gt hr]
    nlinarith
  · intro hgt
    unfold escapeSpeedSq at hgt
    field_simp [ne_of_gt hr] at hgt
    unfold horizonRadius
    field_simp [ne_of_gt hc]
    nlinarith

/-! ### BD3. 红移因子与视界冻结 -/

theorem redshiftFactorSq_eq_gordonGtt {G M c r : ℝ}
    (hc : c ≠ 0) (hr : r ≠ 0) :
    redshiftFactorSq G M c r = 1 - escapeSpeedSq G M r / c ^ 2 := by
  unfold redshiftFactorSq horizonRadius escapeSpeedSq
  field_simp [hc, hr]

theorem redshiftFactorSq_eq_weak_field {G M c r : ℝ}
    (hc : c ≠ 0) (hr : r ≠ 0) :
    redshiftFactorSq G M c r = 1 - 2 * newtonPotential G M r / c ^ 2 := by
  rw [redshiftFactorSq_eq_gordonGtt hc hr]
  unfold escapeSpeedSq newtonPotential
  ring

theorem redshiftFactorSq_eq_zero_at_horizon {G M c : ℝ}
    (hG : 0 < G) (hM : 0 < M) (hc : 0 < c) :
    redshiftFactorSq G M c (horizonRadius G M c) = 0 := by
  have hr : horizonRadius G M c ≠ 0 :=
    ne_of_gt (horizonRadius_pos hG hM hc)
  unfold redshiftFactorSq
  field_simp [hr]

theorem redshiftFactorSq_pos_of_outside {G M c r : ℝ}
    (hG : 0 < G) (hM : 0 < M) (hc : 0 < c) (hr : 0 < r)
    (hout : horizonRadius G M c < r) :
    0 < redshiftFactorSq G M c r := by
  have hrh : 0 < horizonRadius G M c := horizonRadius_pos hG hM hc
  unfold redshiftFactorSq
  field_simp [ne_of_gt hr]
  have hmul : horizonRadius G M c < r := hout
  nlinarith

theorem redshiftFactorSq_neg_inside {G M c r : ℝ}
    (hG : 0 < G) (hM : 0 < M) (hc : 0 < c) (hr : 0 < r)
    (hin : r < horizonRadius G M c) :
    redshiftFactorSq G M c r < 0 := by
  unfold redshiftFactorSq
  field_simp [ne_of_gt hr]
  have hmul : r < horizonRadius G M c := hin
  nlinarith

/-! ### BD4. 向外相位前缘：视界冻结、内部反向 -/

theorem outwardPhaseVelocity_zero_iff (v c : ℝ) :
    outwardPhaseVelocity v c = 0 ↔ v = c := by
  unfold outwardPhaseVelocity
  constructor <;> intro h <;> linarith

theorem outwardPhaseVelocity_neg_iff (v c : ℝ) :
    outwardPhaseVelocity v c < 0 ↔ c < v := by
  unfold outwardPhaseVelocity
  constructor <;> intro h <;> linarith

theorem outwardPhaseVelocity_pos_iff (v c : ℝ) :
    0 < outwardPhaseVelocity v c ↔ v < c := by
  unfold outwardPhaseVelocity
  constructor <;> intro h <;> linarith

theorem no_outward_phase_front_inside {v c : ℝ} (hv : c ≤ v) :
    outwardPhaseVelocity v c ≤ 0 := by
  unfold outwardPhaseVelocity
  linarith

theorem outward_displacement_eq_neg_phaseVelocity_mul_dt (v c dt : ℝ) :
    (v - c) * dt = -outwardPhaseVelocity v c * dt := by
  unfold outwardPhaseVelocity
  ring

end ProjectionPhysics.BlackHoleDerivation
