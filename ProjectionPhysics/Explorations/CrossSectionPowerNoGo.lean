-- ProjectionPhysics — CrossSectionPowerNoGo：截面结构 → 功率判死
--
-- 本模块只做一件桥接工作：把 NeutrinoNoGo 中已有的结构截面
-- `crossSectionStructure` 代入 HiddenPhasePowerNoGo 中已有的功率账本
-- `extractablePower`，得到结构功率 `crossSectionPower`。
--
-- 诚实边界：
--   · 不新增任何物理公设；
--   · 截面只是结构公式（normFactor * GF^2 * phaseSpace * matrixElement2），
--     不给真实数值（GF、相空间绝对值、矩阵元数值仍未由现有公设推出）；
--   · 功率为零 / 非负的结论全部是代入结构公式后的代数后果，
--     不是对真实能量提取装置的存在性断言。

import Mathlib.Basic.Real.Basic
import ProjectionPhysics.Explorations.NeutrinoNoGo
import ProjectionPhysics.Explorations.HiddenPhasePowerNoGo

namespace ProjectionPhysics.CrossSectionPowerNoGo

open ProjectionPhysics
open ProjectionPhysics.NeutrinoNoGo
open ProjectionPhysics.HiddenPhasePowerNoGo

/-! ### CSP1. 把结构截面代入功率账本 -/

/-- 由四个宏观输入与结构截面输入，生成功率账本的输入记录。
    这里只是把已有结构截面填进 `crossSection` 字段，不引入新数值。 -/
noncomputable def crossSectionToExtraction
    (flux targetCount energyPerEvent efficiency : ℝ)
    (x : CrossSectionInputs) : ExtractionInputs where
  flux := flux
  targetCount := targetCount
  energyPerEvent := energyPerEvent
  efficiency := efficiency
  crossSection := crossSectionStructure x

/-- 结构截面经功率账本得到的结构功率。
    注意：这是结构复合，不是数值截面预言。 -/
noncomputable def crossSectionPower
    (flux targetCount energyPerEvent efficiency : ℝ)
    (x : CrossSectionInputs) : ℝ :=
  extractablePower (crossSectionToExtraction flux targetCount energyPerEvent efficiency x)

/-! ### CSP2. 任一截面因子为零 → 结构功率为零 -/

/-- GF 为零，则结构功率为零。 -/
theorem crossSectionPower_zero_if_GF_zero
    (flux targetCount energyPerEvent efficiency : ℝ)
    {x : CrossSectionInputs} (h : x.GF = 0) :
    crossSectionPower flux targetCount energyPerEvent efficiency x = 0 := by
  have hcs : crossSectionStructure x = 0 := crossSection_zero_if_GF_zero h
  simp [crossSectionPower, crossSectionToExtraction, extractablePower, hcs]

/-- 相空间为零，则结构功率为零。 -/
theorem crossSectionPower_zero_if_phaseSpace_zero
    (flux targetCount energyPerEvent efficiency : ℝ)
    {x : CrossSectionInputs} (h : x.phaseSpace = 0) :
    crossSectionPower flux targetCount energyPerEvent efficiency x = 0 := by
  have hcs : crossSectionStructure x = 0 := by
    simp [crossSectionStructure, h]
  simp [crossSectionPower, crossSectionToExtraction, extractablePower, hcs]

/-- 矩阵元平方为零，则结构功率为零。 -/
theorem crossSectionPower_zero_if_matrixElement2_zero
    (flux targetCount energyPerEvent efficiency : ℝ)
    {x : CrossSectionInputs} (h : x.matrixElement2 = 0) :
    crossSectionPower flux targetCount energyPerEvent efficiency x = 0 := by
  have hcs : crossSectionStructure x = 0 := by
    simp [crossSectionStructure, h]
  simp [crossSectionPower, crossSectionToExtraction, extractablePower, hcs]

/-- 归一化因子为零，则结构功率为零。 -/
theorem crossSectionPower_zero_if_normFactor_zero
    (flux targetCount energyPerEvent efficiency : ℝ)
    {x : CrossSectionInputs} (h : x.normFactor = 0) :
    crossSectionPower flux targetCount energyPerEvent efficiency x = 0 := by
  have hcs : crossSectionStructure x = 0 := by
    simp [crossSectionStructure, h]
  simp [crossSectionPower, crossSectionToExtraction, extractablePower, hcs]

/-! ### CSP3. 各因子非负 → 结构功率非负 -/

/-- 截面因子与四个宏观因子均非负时，结构功率非负。 -/
theorem crossSectionPower_nonneg
    (flux targetCount energyPerEvent efficiency : ℝ)
    {x : CrossSectionInputs}
    (hn : 0 ≤ x.normFactor)
    (hp : 0 ≤ x.phaseSpace)
    (hm : 0 ≤ x.matrixElement2)
    (hf : 0 ≤ flux)
    (ht : 0 ≤ targetCount)
    (he : 0 ≤ energyPerEvent)
    (hEff : 0 ≤ efficiency) :
    0 ≤ crossSectionPower flux targetCount energyPerEvent efficiency x := by
  unfold crossSectionPower crossSectionToExtraction extractablePower
  have hcs : 0 ≤ crossSectionStructure x := crossSection_nonneg hn hp hm
  have h1 : 0 ≤ efficiency * flux := mul_nonneg hEff hf
  have h2 : 0 ≤ efficiency * flux * targetCount := mul_nonneg h1 ht
  have h3 : 0 ≤ efficiency * flux * targetCount * energyPerEvent := mul_nonneg h2 he
  exact mul_nonneg h3 hcs

/-! ### CSP4. 不是数值截面预言：False 账本 -/

/-- 本命名空间内的账本项：现有公设未提供数值截面。
    这是本批公设选择的显式账本（与 NeutrinoNoGo 中的同名项分属不同命名空间），
    不是从公设推出的数学悖论，也不是新增物理公设。 -/
def NumericalCrossSectionFromExistingAxiomsProvided : Prop := False

/-- 数值截面在本批账本中缺席；证其否定只是展开账本。 -/
theorem cross_section_power_numerical_not_from_existing_axioms :
    ¬ NumericalCrossSectionFromExistingAxiomsProvided := by
  intro h
  exact h

/-- 结构功率不提供数值截面：账本缺席且功率仅是结构复合。 -/
theorem crossSectionPower_not_numerical_prediction :
    ¬ NumericalCrossSectionFromExistingAxiomsProvided ∧
    (∀ (flux targetCount energyPerEvent efficiency : ℝ) (x : CrossSectionInputs),
      crossSectionPower flux targetCount energyPerEvent efficiency x =
        extractablePower (crossSectionToExtraction flux targetCount energyPerEvent efficiency x)) := by
  constructor
  · exact cross_section_power_numerical_not_from_existing_axioms
  · intro flux targetCount energyPerEvent efficiency x
    rfl

end ProjectionPhysics.CrossSectionPowerNoGo
