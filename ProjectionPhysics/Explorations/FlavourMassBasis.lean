-- ProjectionPhysics — FlavourMassBasis：味基/质量基的 PMNS 对应骨架
--
-- 第二层：不把 PMNS 三角/CP 相位当裸输入矩阵，而把它定义为味基与质量基的重叠。
-- 但由于当前没有完整态空间动力学，基本身仍是显式输入；这里只推导：
--   · 行正交/单位性；
--   · Jarlskog 型 CP-odd 不变量；
--   · CP 共轭使 Jarlskog 变号；
--   · 实矩阵没有 CP-odd 信号。
--
-- 诚实边界：本模块不推导三个混合角与 δ_CP 的数值。

import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace ProjectionPhysics.FlavourMassBasis

open ProjectionPhysics

/-- 三味 PMNS 型矩阵：α 行 = 味，i 列 = 质量本征态。 -/
abbrev PMNSMatrix := Fin 3 → Fin 3 → ℂ

/-- 逐项复共轭矩阵。 -/
def starMatrix (U : PMNSMatrix) : PMNSMatrix :=
  fun a i => star (U a i)

/-- 显式三行内积，避免引入大块 Finset 依赖。 -/
def rowInner (U : PMNSMatrix) (a b : Fin 3) : ℂ :=
  U a 0 * star (U b 0) + U a 1 * star (U b 1) + U a 2 * star (U b 2)

/-- 行正交/单位性。 -/
def rowUnitary (U : PMNSMatrix) : Prop :=
  ∀ a b : Fin 3, rowInner U a b = if a = b then 1 else 0

/-- PMNS 数据：重叠矩阵 + 单位性证明。 -/
structure PMNSData where
  U : PMNSMatrix
  unitarity : rowUnitary U

theorem rowInner_self (U : PMNSData) (a : Fin 3) :
    rowInner U.U a a = 1 := by
  simpa using U.unitarity a a

theorem rowInner_offdiag (U : PMNSData) {a b : Fin 3} (h : a ≠ b) :
    rowInner U.U a b = 0 := by
  simpa [h] using U.unitarity a b

/-- Jarlskog 型 CP-odd 量。 -/
noncomputable def jarlskog (U : PMNSMatrix) (a b i j : Fin 3) : ℝ :=
  (U a i * U b j * star (U a j) * star (U b i)).im

/-- CP 共轭使 Jarlskog 变号。 -/
theorem jarlskog_star (U : PMNSMatrix) (a b i j : Fin 3) :
    jarlskog (starMatrix U) a b i j = -jarlskog U a b i j := by
  simp [jarlskog, starMatrix]
  ring

/-- 若重叠矩阵各项为实数，则 Jarlskog 为零。 -/
def IsRealPMNS (U : PMNSMatrix) : Prop :=
  ∀ a i : Fin 3, (U a i).im = 0

theorem jarlskog_eq_zero_of_real {U : PMNSMatrix} (hU : IsRealPMNS U)
    (a b i j : Fin 3) : jarlskog U a b i j = 0 := by
  unfold jarlskog
  have h1 : (U a i).im = 0 := hU a i
  have h2 : (U b j).im = 0 := hU b j
  have h3 : (U a j).im = 0 := hU a j
  have h4 : (U b i).im = 0 := hU b i
  simp [h1, h2, h3, h4]

end ProjectionPhysics.FlavourMassBasis
