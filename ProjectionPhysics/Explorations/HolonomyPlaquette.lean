-- ProjectionPhysics — HolonomyPlaquette：CP 必要条件的 plaquette phase 判据
--
-- 本模块只形式化判据，不构造非平凡 holonomy defect，也不推出 δ_CP 数值。
-- 实数角相位：κ = θ_ai + θ_bj - θ_aj - θ_bi。
-- 复数 phase：plaquetteHolonomy = θ_ai θ_bj star θ_aj star θ_bi，
-- defect = plaquetteHolonomy - 1。
--
-- 边界：非平凡 defect 的存在性、CP 数值均未推出。

import Mathlib.Tactic

import ProjectionPhysics.Explorations.HiddenSourcePMNS

namespace ProjectionPhysics.HolonomyPlaquette

open ProjectionPhysics
open ProjectionPhysics.FlavourMassBasis
open ProjectionPhysics.HiddenSourcePMNS

/-- 实数角相位矩阵。 -/
abbrev AnglePhase := Fin 3 → Fin 3 → ℝ

/-- 四指标 plaquette phase（角形式）。 -/
def plaquettePhase (θ : AnglePhase) (a b i j : Fin 3) : ℝ :=
  θ a i + θ b j - θ a j - θ b i

/-- 角相位可分解：行角 + 列角。 -/
def AdditiveFactorizablePhase (θ : AnglePhase) : Prop :=
  ∃ r s : Fin 3 → ℝ, ∀ a i, θ a i = r a + s i

/-- 可分解角相位的 plaquette phase 恒为零。 -/
theorem plaquettePhase_eq_zero_of_additiveFactorizable
    (θ : AnglePhase) (hθ : AdditiveFactorizablePhase θ) (a b i j : Fin 3) :
    plaquettePhase θ a b i j = 0 := by
  rcases hθ with ⟨r, s, hr⟩
  unfold plaquettePhase
  rw [hr a i, hr b j, hr a j, hr b i]
  ring

/-- κ ≠ 0 ⇒ 角相位不可分解。 -/
theorem not_additiveFactorizable_of_plaquettePhase_ne_zero
    (θ : AnglePhase) (a b i j : Fin 3)
    (hκ : plaquettePhase θ a b i j ≠ 0) :
    ¬ AdditiveFactorizablePhase θ := by
  intro hfac
  exact hκ (plaquettePhase_eq_zero_of_additiveFactorizable θ hfac a b i j)

/-- 复数 phase 的四指标 plaquette holonomy。 -/
def plaquetteHolonomy (θ : Fin 3 → Fin 3 → ℂ) (a b i j : Fin 3) : ℂ :=
  θ a i * θ b j * star (θ a j) * star (θ b i)

/-- 复数 phase 的 plaquette defect：平凡为 0。 -/
def plaquetteDefect (θ : Fin 3 → Fin 3 → ℂ) (a b i j : Fin 3) : ℂ :=
  plaquetteHolonomy θ a b i j - 1

/-- HiddenSourcePMNS 的可分解相位下，plaquette holonomy 恒为 1。 -/
theorem plaquetteHolonomy_eq_one_of_factorizable
    (θ : Fin 3 → Fin 3 → ℂ) (hθ : FactorizablePhase θ) (a b i j : Fin 3) :
    plaquetteHolonomy θ a b i j = 1 := by
  rcases hθ with ⟨r, s, hr⟩
  simpa [plaquetteHolonomy, hr] using
    (phase_plaquette (r a) (r b) (s i) (s j) (1 : ℂ) 1 1 1)

/-- 可分解复数相位下，plaquette defect 恒为 0。 -/
theorem plaquetteDefect_eq_zero_of_factorizable
    (θ : Fin 3 → Fin 3 → ℂ) (hθ : FactorizablePhase θ) (a b i j : Fin 3) :
    plaquetteDefect θ a b i j = 0 := by
  unfold plaquetteDefect
  rw [plaquetteHolonomy_eq_one_of_factorizable θ hθ a b i j]
  ring

/-- defect ≠ 0 ⇒ 复数相位不可分解。 -/
theorem not_factorizable_of_plaquetteDefect_ne_zero
    (θ : Fin 3 → Fin 3 → ℂ) (a b i j : Fin 3)
    (hdef : plaquetteDefect θ a b i j ≠ 0) :
    ¬ FactorizablePhase θ := by
  intro hfac
  exact hdef (plaquetteDefect_eq_zero_of_factorizable θ hfac a b i j)

private lemma complex_eq_ofReal_self (z : ℂ) (hz : z.im = 0) : z = (z.re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [hz]

private lemma star_eq_self_of_im_zero {z : ℂ} (hz : z.im = 0) : star z = z := by
  rw [complex_eq_ofReal_self z hz]
  simp

/-- 实 PMNS + 单个 plaquette holonomy = 1 ⇒ 该 Jarlskog 项为 0。 -/
theorem jarlskog_eq_zero_of_plaquetteHolonomy_one
    (θ : Fin 3 → Fin 3 → ℂ) (U : PMNSMatrix) (hU : IsRealPMNS U)
    (a b i j : Fin 3)
    (hplaq : plaquetteHolonomy θ a b i j = 1) :
    jarlskog (phasePMNS θ U) a b i j = 0 := by
  have hstarUaj : star (U a j) = U a j := star_eq_self_of_im_zero (hU a j)
  have hstarUbi : star (U b i) = U b i := star_eq_self_of_im_zero (hU b i)
  have hUai : U a i = ((U a i).re : ℂ) := complex_eq_ofReal_self _ (hU a i)
  have hUbj : U b j = ((U b j).re : ℂ) := complex_eq_ofReal_self _ (hU b j)
  have hUaj : U a j = ((U a j).re : ℂ) := complex_eq_ofReal_self _ (hU a j)
  have hUbi : U b i = ((U b i).re : ℂ) := complex_eq_ofReal_self _ (hU b i)
  have himprod : (U a i * U b j * U a j * U b i).im = 0 := by
    rw [hUai, hUbj, hUaj, hUbi]
    simp
  unfold jarlskog
  change (((θ a i * U a i) * (θ b j * U b j) *
      star (θ a j * U a j) * star (θ b i * U b i)).im = 0)
  have hexpr :
      (θ a i * U a i) * (θ b j * U b j) *
          star (θ a j * U a j) * star (θ b i * U b i) =
        plaquetteHolonomy θ a b i j * (U a i * U b j * U a j * U b i) := by
    simp only [star_mul]
    rw [hstarUaj, hstarUbi]
    unfold plaquetteHolonomy
    ring
  rw [hexpr, hplaq, one_mul]
  exact himprod

/-- 实 PMNS + plaquette defect = 0 ⇒ 该 Jarlskog 项为 0。 -/
theorem jarlskog_eq_zero_of_plaquetteDefect_zero
    (θ : Fin 3 → Fin 3 → ℂ) (U : PMNSMatrix) (hU : IsRealPMNS U)
    (a b i j : Fin 3)
    (hdef : plaquetteDefect θ a b i j = 0) :
    jarlskog (phasePMNS θ U) a b i j = 0 := by
  unfold plaquetteDefect at hdef
  exact jarlskog_eq_zero_of_plaquetteHolonomy_one θ U hU a b i j
    (sub_eq_zero.mp hdef)

/-- CP 必要条件：实底层 PMNS 下，J ≠ 0 要求 plaquette defect 非零。
--    这只给出判据，不构造 defect，也不推出 δ_CP 数值。 -/
theorem cp_nonzero_requires_plaquetteDefect_ne_zero
    (θ : Fin 3 → Fin 3 → ℂ) (U : PMNSMatrix) (hU : IsRealPMNS U)
    (a b i j : Fin 3)
    (hJ : jarlskog (phasePMNS θ U) a b i j ≠ 0) :
    plaquetteDefect θ a b i j ≠ 0 := by
  intro hdef
  exact hJ (jarlskog_eq_zero_of_plaquetteDefect_zero θ U hU a b i j hdef)

end ProjectionPhysics.HolonomyPlaquette
