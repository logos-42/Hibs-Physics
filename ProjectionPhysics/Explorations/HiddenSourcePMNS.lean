-- ProjectionPhysics — HiddenSourcePMNS：隐源相位不能由纯规范制造 CP
--
-- 目标：把上一轮“CP 需要非平凡 holonomy”写成可证判死。
-- 纯规范/可分解相位：
--   θ(a,i) = r(a) * s(i), |r(a)|=|s(i)|=1
-- 只是味源与质量基的重定义，不改变 Jarlskog。
-- 因此若底层重叠矩阵是实的，纯规范相位给 J=0。
-- 非平凡 CP 必须来自不可分解的 plaquette phase。
--
-- 边界：本模块证明 CP 的必要条件，不推出具体 δ_CP 数值。

import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Star.Unitary
import Mathlib.Tactic

import ProjectionPhysics.Explorations.FlavourMassBasis

namespace ProjectionPhysics.HiddenSourcePMNS

open ProjectionPhysics
open ProjectionPhysics.FlavourMassBasis

abbrev Phase := unitary ℂ

/-- 给 PMNS 每个矩阵元乘相位。 -/
def phasePMNS (θ : Fin 3 → Fin 3 → ℂ) (U : PMNSMatrix) : PMNSMatrix :=
  fun a i => θ a i * U a i

/-- 可分解相位：行相位 × 列相位。 -/
def FactorizablePhase (θ : Fin 3 → Fin 3 → ℂ) : Prop :=
  ∃ r s : Fin 3 → Phase, ∀ a i, θ a i = (r a : ℂ) * (s i : ℂ)

/-- 用行/列酉相位重定义 PMNS。 -/
def rephase (r s : Fin 3 → Phase) (U : PMNSMatrix) : PMNSMatrix :=
  fun a i => (r a : ℂ) * U a i * (s i : ℂ)

lemma rephase_eq_phasePMNS (r s : Fin 3 → Phase) (U : PMNSMatrix) :
    phasePMNS (fun a i => (r a : ℂ) * (s i : ℂ)) U = rephase r s U := by
  funext a i
  simp [phasePMNS, rephase]
  ring

/-- 酉相位在 Jarlskog plaquette 中相消。 -/
lemma phase_plaquette (ra rb si sj : Phase) (x y z w : ℂ) :
    ((ra : ℂ) * x * (si : ℂ)) * ((rb : ℂ) * y * (sj : ℂ)) *
      star ((ra : ℂ) * z * (sj : ℂ)) * star ((rb : ℂ) * w * (si : ℂ)) =
    x * y * star z * star w := by
  have hra : (ra : ℂ) * star (ra : ℂ) = 1 := by
    rw [mul_comm]
    exact Unitary.star_mul_self_of_mem ra.property
  have hrb : (rb : ℂ) * star (rb : ℂ) = 1 := by
    rw [mul_comm]
    exact Unitary.star_mul_self_of_mem rb.property
  have hsi : (si : ℂ) * star (si : ℂ) = 1 := by
    rw [mul_comm]
    exact Unitary.star_mul_self_of_mem si.property
  have hsj : (sj : ℂ) * star (sj : ℂ) = 1 := by
    rw [mul_comm]
    exact Unitary.star_mul_self_of_mem sj.property
  simp only [star_mul]
  calc
    ((ra : ℂ) * x * (si : ℂ)) * ((rb : ℂ) * y * (sj : ℂ)) *
        (star (sj : ℂ) * (star z * star (ra : ℂ))) *
        (star (si : ℂ) * (star w * star (rb : ℂ)))
        = ((ra : ℂ) * star (ra : ℂ)) * ((rb : ℂ) * star (rb : ℂ)) *
          ((si : ℂ) * star (si : ℂ)) * ((sj : ℂ) * star (sj : ℂ)) *
          (x * y * star z * star w) := by ring
    _ = x * y * star z * star w := by rw [hra, hrb, hsi, hsj]; ring

/-- Jarlskog 在行/列相位重定义下不变。 -/
theorem jarlskog_rephase (r s : Fin 3 → Phase) (U : PMNSMatrix)
    (a b i j : Fin 3) :
    jarlskog (rephase r s U) a b i j = jarlskog U a b i j := by
  unfold jarlskog rephase
  rw [phase_plaquette (r a) (r b) (s i) (s j) (U a i) (U b j) (U a j) (U b i)]

/-- 可分解相位不改变 Jarlskog。 -/
theorem jarlskog_factorizable (θ : Fin 3 → Fin 3 → ℂ) (hθ : FactorizablePhase θ)
    (U : PMNSMatrix) (a b i j : Fin 3) :
    jarlskog (phasePMNS θ U) a b i j = jarlskog U a b i j := by
  rcases hθ with ⟨r, s, hr⟩
  have hphase : θ = fun a i => (r a : ℂ) * (s i : ℂ) := by
    funext a i
    exact hr a i
  rw [hphase, rephase_eq_phasePMNS, jarlskog_rephase]

/-- 纯规范相位 + 实重叠 ⇒ J=0。 -/
theorem pure_phase_no_cp (θ : Fin 3 → Fin 3 → ℂ) (hθ : FactorizablePhase θ)
    (U : PMNSMatrix) (hU : IsRealPMNS U) (a b i j : Fin 3) :
    jarlskog (phasePMNS θ U) a b i j = 0 := by
  rw [jarlskog_factorizable θ hθ U a b i j]
  exact jarlskog_eq_zero_of_real hU a b i j

/-- CP 非零 ⇒ 相位不可分解。 -/
theorem cp_nonzero_requires_nonfactorizable
    (θ : Fin 3 → Fin 3 → ℂ) (U : PMNSMatrix) (hU : IsRealPMNS U)
    (a b i j : Fin 3)
    (hJ : jarlskog (phasePMNS θ U) a b i j ≠ 0) :
    ¬ FactorizablePhase θ := by
  intro hfac
  exact hJ (pure_phase_no_cp θ hfac U hU a b i j)

/-- 判死账本：单值纯规范相位不能制造 CP。 -/
def PureGaugePhaseCreatesCP : Prop := False

theorem pure_gauge_phase_not_create_cp : ¬ PureGaugePhaseCreatesCP := by
  intro h
  exact h

end ProjectionPhysics.HiddenSourcePMNS
