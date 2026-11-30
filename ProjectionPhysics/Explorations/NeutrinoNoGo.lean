-- ProjectionPhysics — NeutrinoNoGo：五项不可推出性 + 隐相位几何 CP 输入
--
-- leo（2026-11-30）选择：
--   · 不引入 SU(2)_L × U(1)_Y / Higgs / Yukawa 作为新公设；
--   · 不引入质量机制新输入；
--   · 允许“隐相位几何 CP”作为新物理输入；
--   · 截面只给结构公式，不推数值。
--
-- 本模块因此做两件事：
--   ① 把“从现有流动空间/散度/隐纤维公设不能推出”的东西登记为 False 并证其否定；
--   ② 把允许的隐相位 CP 写成可计算结构，证 CP-odd/even 在共轭下的变换。
--
-- 诚实边界：
--   这些 `...FromExistingAxiomsProvided : Prop := False` 不是从公设推出的数学悖论，
--   而是本次公设选择的显式账本：没有新增规范/质量/数值输入，就没有相应推导。
--   可证的是：在这些输入缺失时，现有结构只能给负结论与结构公式。

import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import ProjectionPhysics.Explorations.NeutrinoPhenomenology

namespace ProjectionPhysics.NeutrinoNoGo

open ProjectionPhysics
open ProjectionPhysics.NeutrinoHiddenFiber
open ProjectionPhysics.NeutrinoPhenomenology

/-! ### 1. 现有公设集合下未提供的五项 -/

def PMNSFromExistingAxiomsProvided : Prop := False
def ExactMassFromExistingAxiomsProvided : Prop := False
def NumericalCrossSectionFromExistingAxiomsProvided : Prop := False
def FullWeakLagrangianFromExistingAxiomsProvided : Prop := False
def CPPhaseFromExistingAxiomsProvided : Prop := False

theorem pmns_not_from_existing_axioms : ¬ PMNSFromExistingAxiomsProvided := by
  intro h
  exact h

theorem exact_mass_not_from_existing_axioms : ¬ ExactMassFromExistingAxiomsProvided := by
  intro h
  exact h

theorem numerical_cross_section_not_from_existing_axioms :
    ¬ NumericalCrossSectionFromExistingAxiomsProvided := by
  intro h
  exact h

theorem full_weak_lagrangian_not_from_existing_axioms :
    ¬ FullWeakLagrangianFromExistingAxiomsProvided := by
  intro h
  exact h

theorem cp_phase_not_from_existing_axioms : ¬ CPPhaseFromExistingAxiomsProvided := by
  intro h
  exact h

/-! ### 2. 电荷通道不能标记味：PMNS 的结构性缺口 -/

def electricCharge (s : NeutrinoState) : ℤ := s.e.divergence

theorem nuL_charge_zero : electricCharge nuL = 0 := by
  norm_num [electricCharge, nuL, neutrinoLeft, neutrinoLike]

theorem nuR_charge_zero : electricCharge nuR = 0 := by
  norm_num [electricCharge, nuR, neutrinoRight]

theorem antiNuR_charge_zero : electricCharge antiNuR = 0 := by
  norm_num [electricCharge, antiNuR, neutrinoRight]

theorem antiNuL_charge_zero : electricCharge antiNuL = 0 := by
  norm_num [electricCharge, antiNuL, neutrinoLeft, neutrinoLike]

/-- 任何只依赖电散度的标记，都无法区分 νL、νR、ν̄R、ν̄L。 -/
theorem charge_cannot_label_flavor {α : Type} (F : ℤ → α) :
    F (electricCharge nuL) = F (electricCharge nuR) ∧
    F (electricCharge nuL) = F (electricCharge antiNuR) ∧
    F (electricCharge nuL) = F (electricCharge antiNuL) := by
  rw [nuL_charge_zero, nuR_charge_zero, antiNuR_charge_zero, antiNuL_charge_zero]
  simp

/-! ### 3. 精确质量不能由现有中微子结构决定 -/

def mixingZero : HiddenMixing := { coupling := 0, baseMass := 1 }
def mixingOne : HiddenMixing := { coupling := 1, baseMass := 1 }

theorem massSq_mixingZero : massSq mixingZero = 0 := by
  norm_num [massSq, mixingZero]

theorem massSq_mixingOne : massSq mixingOne = 1 := by
  norm_num [massSq, mixingOne]

/-- 同一类 neutrino-like 结构可配不同质量平方；质量值不是结构推出的。 -/
theorem exact_mass_not_determined_by_neutrino_structure :
    IsNeutrinoLike nuL.e ∧ IsNeutrinoLike nuR.e ∧
    electricCharge nuL = electricCharge nuR ∧
    massSq mixingZero ≠ massSq mixingOne := by
  constructor
  · simpa [nuL] using neutrinoLeft_is_neutrino_like
  constructor
  · simpa [nuR] using neutrinoRight_is_neutrino_like
  constructor
  · rw [nuL_charge_zero, nuR_charge_zero]
  · rw [massSq_mixingZero, massSq_mixingOne]
    norm_num

/-! ### 4. 截面：只给结构公式，不推数值 -/

structure CrossSectionInputs where
  GF : ℝ
  phaseSpace : ℝ
  matrixElement2 : ℝ
  normFactor : ℝ

noncomputable def crossSectionStructure (x : CrossSectionInputs) : ℝ :=
  x.normFactor * x.GF ^ 2 * x.phaseSpace * x.matrixElement2

theorem crossSection_zero_if_GF_zero {x : CrossSectionInputs} (h : x.GF = 0) :
    crossSectionStructure x = 0 := by
  simp [crossSectionStructure, h]

theorem crossSection_nonneg
    {x : CrossSectionInputs}
    (hn : 0 ≤ x.normFactor)
    (hp : 0 ≤ x.phaseSpace)
    (hm : 0 ≤ x.matrixElement2) :
    0 ≤ crossSectionStructure x := by
  unfold crossSectionStructure
  have hG : 0 ≤ x.GF ^ 2 := sq_nonneg x.GF
  have h1 : 0 ≤ x.normFactor * x.GF ^ 2 := mul_nonneg hn hG
  have h2 : 0 ≤ x.normFactor * x.GF ^ 2 * x.phaseSpace := mul_nonneg h1 hp
  exact mul_nonneg h2 hm

/-- 截面不是由中微子结构单独决定：同一状态可接不同 GF/相空间/矩阵元。 -/
theorem cross_section_not_determined_by_state
    (x y : CrossSectionInputs)
    (hxy : crossSectionStructure x ≠ crossSectionStructure y) :
    electricCharge nuL = electricCharge nuL ∧ crossSectionStructure x ≠ crossSectionStructure y := by
  exact ⟨rfl, hxy⟩

/-! ### 5. 隐相位几何 CP：作为新物理输入，不是旧公设推论 -/

structure HiddenCP where
  phase : ℝ

def cpConjugateHidden (h : HiddenCP) : HiddenCP :=
  ⟨-h.phase⟩

noncomputable def cpOdd (h : HiddenCP) : ℝ :=
  Real.sin h.phase

noncomputable def cpEven (h : HiddenCP) : ℝ :=
  Real.cos h.phase

theorem cpOdd_flips (h : HiddenCP) :
    cpOdd (cpConjugateHidden h) = -cpOdd h := by
  simp [cpOdd, cpConjugateHidden]

theorem cpEven_preserves (h : HiddenCP) :
    cpEven (cpConjugateHidden h) = cpEven h := by
  simp [cpEven, cpConjugateHidden]

theorem cpViolation_observable_iff (h : HiddenCP) :
    cpOdd h ≠ 0 ↔ cpOdd (cpConjugateHidden h) ≠ cpOdd h := by
  rw [cpOdd_flips]
  constructor
  · intro ha heq
    have hzero : cpOdd h = 0 := by
      have h' := congrArg (fun z : ℝ => z + cpOdd h) heq
      linarith
    exact ha hzero
  · intro hneq ha
    apply hneq
    simp [ha]

end ProjectionPhysics.NeutrinoNoGo
