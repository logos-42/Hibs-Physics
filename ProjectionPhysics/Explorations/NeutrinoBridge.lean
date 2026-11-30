-- ProjectionPhysics — NeutrinoBridge：PMNS / 质量 / 截面的结构桥接
--
-- 这一步补的是“旧量如何落到流动态空间”的桥，不补标准模型数值。
--   可证：
--     · 若给出味基/质量基的重叠与单位性，就能生成 PMNSData；
--     · 质量是 μ 响应：m=M0(1−μ)，反向不变，非负条件可证；
--     · 截面中的矩阵元可取为 PMNS 重叠模方，结构截面非负且 GF=0 时为零。
--
-- 仍然不推出：三个 PMNS 角、质量数值、GF、相空间绝对值、完整弱拉氏量。

import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import ProjectionPhysics.Explorations.FlowStateSpace
import ProjectionPhysics.Explorations.FlavourMassBasis
import ProjectionPhysics.Explorations.NeutrinoNoGo

namespace ProjectionPhysics.NeutrinoBridge

open ProjectionPhysics
open ProjectionPhysics.FlowStateSpace
open ProjectionPhysics.FlavourMassBasis
open ProjectionPhysics.NeutrinoNoGo

/-- 三位复向量，用来承载味态/质量态的坐标。 -/
abbrev Vec3 := Fin 3 → ℂ

/-- 显式三坐标内积：u·v*。 -/
def inner3 (u v : Vec3) : ℂ :=
  u 0 * star (v 0) + u 1 * star (v 1) + u 2 * star (v 2)

/-- 味基/质量基的结构桥：重叠矩阵由 inner3 给出，单位性为显式证明输入。 -/
structure FlavourMassBridge where
  flavor : Fin 3 → Vec3
  mass : Fin 3 → Vec3
  U : PMNSMatrix
  overlap_eq : ∀ a i : Fin 3, U a i = inner3 (flavor a) (mass i)
  unitarity : rowUnitary U

/-- 从桥接数据生成 PMNSData。 -/
def toPMNSData (B : FlavourMassBridge) : PMNSData :=
  { U := B.U
    unitarity := B.unitarity }

theorem toPMNSData_overlap (B : FlavourMassBridge) (a i : Fin 3) :
    (toPMNSData B).U a i = inner3 (B.flavor a) (B.mass i) := by
  exact B.overlap_eq a i

/-- 质量响应：AMC1 的结构形式 m=M0(1−μ)。 -/
def massOfFlowState (M0 : ℝ) (s : FlowState) : ℝ :=
  M0 * massFactor s

theorem massOfFlowState_nonneg {M0 : ℝ} {s : FlowState}
    (hM0 : 0 ≤ M0) (hmu : s.mu ≤ 1) :
    0 ≤ massOfFlowState M0 s := by
  unfold massOfFlowState massFactor
  exact mul_nonneg hM0 (sub_nonneg.mpr hmu)

theorem massOfFlowState_reverse (M0 : ℝ) (s : FlowState) :
    massOfFlowState M0 (reverseFlow s) = massOfFlowState M0 s := by
  simp [massOfFlowState, massFactor, reverseFlow]

/-- PMNS 重叠模方作为结构矩阵元。 -/
noncomputable def overlapMatrixElement2 (U : PMNSMatrix) (a i : Fin 3) : ℝ :=
  Complex.normSq (U a i)

theorem overlapMatrixElement2_nonneg (U : PMNSMatrix) (a i : Fin 3) :
    0 ≤ overlapMatrixElement2 U a i := by
  exact Complex.normSq_nonneg (U a i)

/-- 用 PMNS 重叠模方替代截面模板中的 |M|²。 -/
noncomputable def structuralCrossSectionFromPMNS
    (x : CrossSectionInputs) (U : PMNSMatrix) (a i : Fin 3) : ℝ :=
  x.normFactor * x.GF ^ 2 * x.phaseSpace * overlapMatrixElement2 U a i

theorem structuralCrossSectionFromPMNS_zero_GF
    (x : CrossSectionInputs) (U : PMNSMatrix) (a i : Fin 3) (h : x.GF = 0) :
    structuralCrossSectionFromPMNS x U a i = 0 := by
  simp [structuralCrossSectionFromPMNS, h]

theorem structuralCrossSectionFromPMNS_nonneg
    {x : CrossSectionInputs} (U : PMNSMatrix) (a i : Fin 3)
    (hn : 0 ≤ x.normFactor) (hp : 0 ≤ x.phaseSpace) :
    0 ≤ structuralCrossSectionFromPMNS x U a i := by
  unfold structuralCrossSectionFromPMNS
  have hG : 0 ≤ x.GF ^ 2 := sq_nonneg x.GF
  have hM := overlapMatrixElement2_nonneg U a i
  have h1 : 0 ≤ x.normFactor * x.GF ^ 2 := mul_nonneg hn hG
  have h2 : 0 ≤ x.normFactor * x.GF ^ 2 * x.phaseSpace := mul_nonneg h1 hp
  exact mul_nonneg h2 hM

end ProjectionPhysics.NeutrinoBridge
