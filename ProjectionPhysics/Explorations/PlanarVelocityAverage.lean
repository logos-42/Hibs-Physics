-- ProjectionPhysics — PlanarVelocityAverage：平面圆周运动的时间平均
--
-- 干净待办下一步：把“x/y 平面双子方向近对称”从瞬时假设改成周期平均定理。
-- 平面圆周运动：
--   v_x(t)=A cos(ωt), v_y(t)=A sin(ωt)
-- 在一周期 T=2π/ω 上：
--   <v_x²>=<v_y²>=A²/2
-- 若法向分量是常量 B，则：
--   <v_z²>=B²
-- 因此 B²≠A²/2 给“两近一远”的平均结构。
--
-- 这不是新本体；它使用已有 SLS1/Clifford 的平面 x/y 线索。

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace ProjectionPhysics.PlanarVelocityAverage

open scoped BigOperators

/-- 一周期上的均方读出。 -/
noncomputable def meanSquare (f : ℝ → ℝ) (T : ℝ) : ℝ :=
  (1 / T) * ∫ t in (0 : ℝ)..T, (f t) ^ 2

/-- 周期 T=2π/ω 非零。 -/
lemma period_ne_zero {ω : ℝ} (hω : ω ≠ 0) : (2 * Real.pi / ω) ≠ 0 := by
  exact div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hω

/-- 换元后的上端点：ω*(2π/ω)=2π。 -/
lemma omega_mul_period {ω : ℝ} (hω : ω ≠ 0) :
    ω * (2 * Real.pi / ω) = 2 * Real.pi := by
  field_simp [hω]

/-- 常值分量的均方。 -/
theorem meanSquare_const (B T : ℝ) (hT : T ≠ 0) :
    meanSquare (fun _ : ℝ => B) T = B ^ 2 := by
  unfold meanSquare
  simp [hT]

/-- x 分量 A cos(ωt) 的均方。 -/
theorem meanSquare_cos (A ω : ℝ) (hω : ω ≠ 0) :
    meanSquare (fun t : ℝ => A * Real.cos (ω * t)) (2 * Real.pi / ω) = A ^ 2 / 2 := by
  unfold meanSquare
  have hT : (2 * Real.pi / ω) ≠ 0 := period_ne_zero hω
  have hbound : ω * (2 * Real.pi / ω) = 2 * Real.pi := omega_mul_period hω
  calc
    (1 / (2 * Real.pi / ω)) *
        (∫ t in (0 : ℝ)..(2 * Real.pi / ω), (A * Real.cos (ω * t)) ^ 2)
        = (1 / (2 * Real.pi / ω)) *
            (A ^ 2 * (∫ t in (0 : ℝ)..(2 * Real.pi / ω), (Real.cos (ω * t)) ^ 2)) := by
              congr 1
              simp_rw [mul_pow]
              rw [intervalIntegral.integral_const_mul]
    _ = (1 / (2 * Real.pi / ω)) *
            (A ^ 2 * (ω⁻¹ * ∫ u in (0 : ℝ)..(2 * Real.pi), (Real.cos u) ^ 2)) := by
              rw [intervalIntegral.integral_comp_mul_left (fun u : ℝ => (Real.cos u) ^ 2) hω]
              simp [hbound]
    _ = A ^ 2 / 2 := by
              simp [Real.cos_two_pi]
              field_simp [hω, Real.pi_ne_zero]

/-- y 分量 A sin(ωt) 的均方。 -/
theorem meanSquare_sin (A ω : ℝ) (hω : ω ≠ 0) :
    meanSquare (fun t : ℝ => A * Real.sin (ω * t)) (2 * Real.pi / ω) = A ^ 2 / 2 := by
  unfold meanSquare
  have hT : (2 * Real.pi / ω) ≠ 0 := period_ne_zero hω
  have hbound : ω * (2 * Real.pi / ω) = 2 * Real.pi := omega_mul_period hω
  calc
    (1 / (2 * Real.pi / ω)) *
        (∫ t in (0 : ℝ)..(2 * Real.pi / ω), (A * Real.sin (ω * t)) ^ 2)
        = (1 / (2 * Real.pi / ω)) *
            (A ^ 2 * (∫ t in (0 : ℝ)..(2 * Real.pi / ω), (Real.sin (ω * t)) ^ 2)) := by
              congr 1
              simp_rw [mul_pow]
              rw [intervalIntegral.integral_const_mul]
    _ = (1 / (2 * Real.pi / ω)) *
            (A ^ 2 * (ω⁻¹ * ∫ u in (0 : ℝ)..(2 * Real.pi), (Real.sin u) ^ 2)) := by
              rw [intervalIntegral.integral_comp_mul_left (fun u : ℝ => (Real.sin u) ^ 2) hω]
              simp [hbound]
    _ = A ^ 2 / 2 := by
              simp [Real.sin_two_pi]
              field_simp [hω, Real.pi_ne_zero]

/-- 平面双子方向的均方相等。 -/
theorem planar_mean_square_equality (A ω : ℝ) (hω : ω ≠ 0) :
    meanSquare (fun t : ℝ => A * Real.cos (ω * t)) (2 * Real.pi / ω) =
      meanSquare (fun t : ℝ => A * Real.sin (ω * t)) (2 * Real.pi / ω) := by
  rw [meanSquare_cos A ω hω, meanSquare_sin A ω hω]

/-- 法向常值分量与平面均方不同，则出现两近一远。 -/
theorem normal_mean_square_splits (A B ω : ℝ) (hω : ω ≠ 0)
    (hB : B ^ 2 ≠ A ^ 2 / 2) :
    meanSquare (fun _ : ℝ => B) (2 * Real.pi / ω) ≠
      meanSquare (fun t : ℝ => A * Real.cos (ω * t)) (2 * Real.pi / ω) := by
  rw [meanSquare_const B (2 * Real.pi / ω) (period_ne_zero hω), meanSquare_cos A ω hω]
  exact hB

/-- 均方权重：把均方除以同一个 c²，不改变相等/不等判据。 -/
noncomputable def meanSquareWeight (f : ℝ → ℝ) (T c2 : ℝ) : ℝ :=
  meanSquare f T / c2

theorem planar_mean_weight_equality (A ω c2 : ℝ) (hω : ω ≠ 0) :
    meanSquareWeight (fun t : ℝ => A * Real.cos (ω * t)) (2 * Real.pi / ω) c2 =
      meanSquareWeight (fun t : ℝ => A * Real.sin (ω * t)) (2 * Real.pi / ω) c2 := by
  unfold meanSquareWeight
  rw [planar_mean_square_equality A ω hω]

end ProjectionPhysics.PlanarVelocityAverage
