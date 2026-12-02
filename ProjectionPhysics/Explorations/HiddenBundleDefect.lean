-- ProjectionPhysics — HiddenBundleDefect：最小 hidden bundle defect 的代数骨架
--
-- 本模块只做代数骨架：
--   · 方形四边相位 e : Fin 4 → Phase；
--   · plaquette holonomy 为四边乘积；
--   · 纯规范连接来自四个顶点相位 g i，边相位为 (g i)⁻¹ * g (i+1)；
--   · 纯规范闭合 holonomy 恒为 1；
--   · 单边缺陷 d ≠ 1 时 plaquette holonomy = d ≠ 1；
--   · 因此非平凡 plaquette holonomy 不可由同一纯规范给出。
--
-- CP 接口：本模块导入 HolonomyPlaquette 的判据：实底层 PMNS 下 J ≠ 0
-- 要求 plaquette holonomy ≠ 1，也就是要求这种不可分解的 plaquette 相位。
--
-- 边界：本模块不推出真实 hidden bundle 拓扑、不引入标准模型规范群或新本体、
-- 不构造物理缺陷源、不推出 δ_CP 数值。

import Mathlib.Tactic

import ProjectionPhysics.Explorations.HiddenGaugeField
import ProjectionPhysics.Explorations.HiddenSourcePMNS
import ProjectionPhysics.Explorations.HolonomyPlaquette

namespace ProjectionPhysics.HiddenBundleDefect

open ProjectionPhysics
open ProjectionPhysics.FlavourMassBasis
open ProjectionPhysics.HiddenGaugeField
open ProjectionPhysics.HiddenSourcePMNS

/-- 边相位沿用 HiddenSourcePMNS 中的酉相位接口。 -/
abbrev EdgePhase := Phase

/-- 方形四顶点的单方向循环格：第 0 方向总是走到下一个顶点。 -/
def cyclicSquare : Lattice (Fin 4) 1 where
  step v _ := v + 1
  commute v i j := by
    fin_cases i
    fin_cases j
    rfl

/-- 绕方形一周的四步路径。 -/
def squarePath : List (Fin 1) := [0, 0, 0, 0]

/-- 四边相位；索引 0,1,2,3 依次是闭合方形的四条边。 -/
def plaquetteHolonomy (e : Fin 4 → EdgePhase) : EdgePhase :=
  e 0 * e 1 * e 2 * e 3

/-- HiddenGaugeField 的路径 holonomy 在 cyclicSquare 上正好是四边乘积。 -/
lemma holonomy_eq_plaquetteHolonomy (e : Fin 4 → EdgePhase) :
    holonomy cyclicSquare (fun v _ => e v) 0 squarePath = plaquetteHolonomy e := by
  simp [squarePath, cyclicSquare, holonomy, plaquetteHolonomy, mul_assoc]

/-- 四步路径确实闭合。 -/
lemma squareEndpoint : endpoint cyclicSquare 0 squarePath = 0 := by
  simp [squarePath, cyclicSquare, endpoint]

/-- 从四个顶点相位得到的纯规范边相位：边 i 从顶点 i 走到 i+1。 -/
def pureGaugeEdges (g : Fin 4 → EdgePhase) : Fin 4 → EdgePhase :=
  fun i => (g i)⁻¹ * g (i + 1)

/-- 纯规范边相位就是 HiddenGaugeField.pureConnection 在循环方格上的形式。 -/
lemma pureGaugeEdges_eq_pureConnection (g : Fin 4 → EdgePhase) :
    (fun v (_ : Fin 1) => pureGaugeEdges g v) = pureConnection cyclicSquare g := by
  funext v i
  fin_cases i
  rfl

/-- 纯规范连接的闭合 plaquette holonomy 恒为 1。 -/
theorem plaquetteHolonomy_pureGauge_one (g : Fin 4 → EdgePhase) :
    plaquetteHolonomy (pureGaugeEdges g) = 1 := by
  rw [← holonomy_eq_plaquetteHolonomy]
  rw [pureGaugeEdges_eq_pureConnection]
  rw [HiddenGaugeField.pureConnection_holonomy (L := cyclicSquare) g 0 squarePath]
  rw [squareEndpoint]
  simp

/-- 最小缺陷见证：只有第 3 条边带非平凡相位 d，其余三边为 1。 -/
def oneDefectEdges (d : EdgePhase) : Fin 4 → EdgePhase :=
  fun i => if i = 3 then d else 1

/-- 单边缺陷的 plaquette holonomy 就是这个缺陷相位。 -/
theorem plaquetteHolonomy_oneDefect (d : EdgePhase) :
    plaquetteHolonomy (oneDefectEdges d) = d := by
  simp [plaquetteHolonomy, oneDefectEdges]

/-- 边相位可分解为同一纯规范，当且仅当存在四个顶点相位生成它。 -/
def IsPureGaugeEdgePhase (e : Fin 4 → EdgePhase) : Prop :=
  ∃ g : Fin 4 → EdgePhase, e = pureGaugeEdges g

/-- 非平凡 plaquette holonomy 排除纯规范分解。 -/
theorem not_isPureGaugeEdgePhase_of_plaquetteHolonomy_ne_one
    {e : Fin 4 → EdgePhase} (h : plaquetteHolonomy e ≠ 1) :
    ¬ IsPureGaugeEdgePhase e := by
  rintro ⟨g, hg⟩
  exact h (by
    rw [hg]
    exact plaquetteHolonomy_pureGauge_one g)

/-- 单边缺陷 d ≠ 1 不是纯规范边相位。 -/
theorem oneDefectEdges_not_isPureGaugeEdgePhase {d : EdgePhase} (hd : d ≠ 1) :
    ¬ IsPureGaugeEdgePhase (oneDefectEdges d) := by
  apply not_isPureGaugeEdgePhase_of_plaquetteHolonomy_ne_one
  rw [plaquetteHolonomy_oneDefect]
  exact hd

/-- CP 接口：实底层 PMNS 下，非零 Jarlskog 要求复数相位 plaquette holonomy ≠ 1。
-- 这只是导入 HolonomyPlaquette 的判据，不构造物理缺陷，也不推出 δ_CP 数值。 -/
theorem cp_nonzero_requires_plaquetteHolonomy_ne_one
    (θ : Fin 3 → Fin 3 → ℂ) (U : PMNSMatrix) (hU : IsRealPMNS U)
    (a b i j : Fin 3)
    (hJ : jarlskog (phasePMNS θ U) a b i j ≠ 0) :
    HolonomyPlaquette.plaquetteHolonomy θ a b i j ≠ 1 := by
  intro hplaq
  have hdef : HolonomyPlaquette.plaquetteDefect θ a b i j = 0 := by
    unfold HolonomyPlaquette.plaquetteDefect
    rw [hplaq]
    ring
  exact hJ (HolonomyPlaquette.jarlskog_eq_zero_of_plaquetteDefect_zero θ U hU a b i j hdef)

/-- CP 接口：同样的非零 Jarlskog 条件下，相位不可分解；在本模块中这对应
-- 非平凡 plaquette holonomy 不可由纯规范边相位给出。 -/
theorem cp_nonzero_requires_nonFactorizablePhase
    (θ : Fin 3 → Fin 3 → ℂ) (U : PMNSMatrix) (hU : IsRealPMNS U)
    (a b i j : Fin 3)
    (hJ : jarlskog (phasePMNS θ U) a b i j ≠ 0) :
    ¬ FactorizablePhase θ := by
  exact HiddenSourcePMNS.cp_nonzero_requires_nonfactorizable θ U hU a b i j hJ

end ProjectionPhysics.HiddenBundleDefect
