-- ProjectionPhysics — MassScaleBridge：结构质量谱 → 绝对尺度的**最小桥接口**
--
-- 输入是两处已有结构：
--   1. CompactHiddenFiberMode / CompactPlaneAmplitude：
--      最低半角模 m=1 给 ω² = c²/(4R²)（纯结构因子，没有绝对尺度）。
--   2. 强耦合格点间隙（SpiralLattice.GapTheorem 的 GP3 读法）：
--      Δ = 4·(g²/2a) = 2g²/a（绝对尺度输入）。
--
-- 本模块只做一件事：把物理质量平方写成
--     m² = Δ · (ω² · N)      （N = 内部流强 normSq）
-- 并证明两个模的质量平方比中共同尺度 Δ 完全相消：
--     mᵢ²/mⱼ² = (ωᵢ²·Nᵢ)/(ωⱼ²·Nⱼ)；同幅时进一步 = ωᵢ²/ωⱼ²。
--
-- 诚实边界（写死）：
--   · 不推出 g, a, R, c 的物理数值；Δ 只是作为接口输入的标定尺度。
--   · 不推出任何 eV / MeV / GeV 质量数；不引入 ℏ，不做量纲还原。
--   · 这只是尺度桥接口，不是质量起源的推导。

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

import ProjectionPhysics.Explorations.HiddenFiberSpectrum
import ProjectionPhysics.Explorations.CompactHiddenFiberMode
import ProjectionPhysics.Explorations.CompactPlaneAmplitude

noncomputable section
namespace ProjectionPhysics.MassScaleBridge

open scoped BigOperators
open ProjectionPhysics
open ProjectionPhysics.HiddenFiberSpectrum
open ProjectionPhysics.CompactHiddenFiberMode
open ProjectionPhysics.CompactPlaneAmplitude

/-! ### 1. 尺度输入 -/

/-- 尺度数据：紧致半径 R、相位载体 c、耦合 g、格距 a。全取正，保证分母非零。 -/
structure ScaleData where
  R : ℝ
  c : ℝ
  g : ℝ
  a : ℝ
  R_pos : 0 < R
  c_pos : 0 < c
  g_pos : 0 < g
  a_pos : 0 < a

/-! ### 2. 结构因子：半角模的 ω² -/

/-- 复用 CompactHiddenFiberMode.omegaSq，并固定到同一个尺度数据上。 -/
def modeOmegaSq (D : ScaleData) (m : ℤ) : ℝ :=
  omegaSq D.R D.c m

theorem modeOmegaSq_nonneg (D : ScaleData) (m : ℤ) : 0 ≤ modeOmegaSq D m := by
  unfold modeOmegaSq
  exact omegaSq_nonneg D.R D.c m

/-- 最低半角模 m=1 的频平方。由 CompactPlaneAmplitude 的 A²=ω²R²=c²/4 反解 ω²。 -/
theorem omegaSq_half_angle (R c : ℝ) (hR : R ≠ 0) :
    omegaSq R c 1 = c ^ 2 / (4 * R ^ 2) := by
  have hs := orbitalSpeedSq_half R c hR
  unfold orbitalSpeedSq at hs
  have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR
  calc
    omegaSq R c 1 = (omegaSq R c 1 * R ^ 2) / R ^ 2 := by
      field_simp [hR2]
    _ = (c ^ 2 / 4) / R ^ 2 := by rw [hs]
    _ = c ^ 2 / (4 * R ^ 2) := by ring_nf

theorem modeOmegaSq_half (D : ScaleData) :
    modeOmegaSq D 1 = D.c ^ 2 / (4 * D.R ^ 2) := by
  unfold modeOmegaSq
  exact omegaSq_half_angle D.R D.c (ne_of_gt D.R_pos)

/-! ### 3. 绝对尺度：强耦合间隙 Δ = 2g²/a -/

/-- 格点强耦合间隙（GP3 的能标读法）：Δ = 2g²/a。这里作为最小接口定义。 -/
def gap (D : ScaleData) : ℝ := 2 * D.g ^ 2 / D.a

theorem gap_pos (D : ScaleData) : 0 < gap D := by
  unfold gap
  have hg2 : 0 < D.g ^ 2 := sq_pos_of_pos D.g_pos
  exact div_pos (mul_pos (by norm_num) hg2) D.a_pos

/-- 桥用的共同尺度就是间隙 Δ；正性保证它可被约去。 -/
def scale (D : ScaleData) : ℝ := gap D

theorem scale_pos (D : ScaleData) : 0 < scale D := by
  unfold scale
  exact gap_pos D

theorem scale_ne_zero (D : ScaleData) : scale D ≠ 0 := ne_of_gt (scale_pos D)

/-! ### 4. 物理质量平方 = 尺度 × 结构因子 -/

/-- 结构质量平方：频率平方 × 内部流强（不含绝对尺度）。 -/
def structuralMassSq [Fintype ι] (D : ScaleData) (m : ℤ) (u : HiddenVector ι) : ℝ :=
  modeOmegaSq D m * normSq u

theorem structuralMassSq_nonneg [Fintype ι] (D : ScaleData) (m : ℤ)
    (u : HiddenVector ι) : 0 ≤ structuralMassSq D m u := by
  unfold structuralMassSq
  exact mul_nonneg (modeOmegaSq_nonneg D m) (normSq_nonneg u)

/-- 物理质量平方接口：m² = Δ · (ω² · N) = gap · structuralMassSq。 -/
def physicalMassSq [Fintype ι] (D : ScaleData) (m : ℤ) (u : HiddenVector ι) : ℝ :=
  scale D * structuralMassSq D m u

theorem physicalMassSq_nonneg [Fintype ι] (D : ScaleData) (m : ℤ)
    (u : HiddenVector ι) : 0 ≤ physicalMassSq D m u := by
  unfold physicalMassSq
  exact mul_nonneg (le_of_lt (scale_pos D)) (structuralMassSq_nonneg D m u)

/-- 半角模的显式桥公式：m²(1) = (2g²/a) · (c²/(4R²)) · N。 -/
theorem halfAngle_physicalMassSq [Fintype ι] (D : ScaleData) (u : HiddenVector ι) :
    physicalMassSq D 1 u = gap D * (D.c ^ 2 / (4 * D.R ^ 2)) * normSq u := by
  unfold physicalMassSq scale structuralMassSq
  rw [modeOmegaSq_half D]
  ring

/-! ### 5. 主定理：共同尺度在质量比中相消 -/

/-- MSB1 ★★ 尺度相消：两个模的质量平方比与 Δ 无关。 -/
theorem physicalMassSq_ratio [Fintype ι] (D : ScaleData) (mᵢ mⱼ : ℤ)
    (uᵢ uⱼ : HiddenVector ι) :
    physicalMassSq D mᵢ uᵢ / physicalMassSq D mⱼ uⱼ =
      structuralMassSq D mᵢ uᵢ / structuralMassSq D mⱼ uⱼ := by
  unfold physicalMassSq
  rw [mul_div_mul_left _ _ (scale_ne_zero D)]

/-- MSB1b 展开版：mᵢ²/mⱼ² = (ωᵢ²·Nᵢ)/(ωⱼ²·Nⱼ)。 -/
theorem physicalMassSq_ratio_omega_norm [Fintype ι] (D : ScaleData) (mᵢ mⱼ : ℤ)
    (uᵢ uⱼ : HiddenVector ι) :
    physicalMassSq D mᵢ uᵢ / physicalMassSq D mⱼ uⱼ =
      (modeOmegaSq D mᵢ * normSq uᵢ) / (modeOmegaSq D mⱼ * normSq uⱼ) := by
  rw [physicalMassSq_ratio]
  rfl

/-- MSB2 ★★ 同幅时流强也相消，比值只剩频率平方之比。 -/
theorem physicalMassSq_ratio_same_amplitude [Fintype ι] (D : ScaleData) (mᵢ mⱼ : ℤ)
    (u : HiddenVector ι) (hN : normSq u ≠ 0) :
    physicalMassSq D mᵢ u / physicalMassSq D mⱼ u =
      modeOmegaSq D mᵢ / modeOmegaSq D mⱼ := by
  rw [physicalMassSq_ratio]
  unfold structuralMassSq
  rw [mul_div_mul_right _ _ hN]

/-- MSB2b 半角模对任意模：Δ 与共同 normSq 都不出现。 -/
theorem halfAngle_ratio_scale_free [Fintype ι] (D : ScaleData) (m : ℤ)
    (u : HiddenVector ι) (hN : normSq u ≠ 0) :
    physicalMassSq D 1 u / physicalMassSq D m u =
      (D.c ^ 2 / (4 * D.R ^ 2)) / modeOmegaSq D m := by
  rw [physicalMassSq_ratio_same_amplitude D 1 m u hN]
  rw [modeOmegaSq_half D]

/-! ### 6. 边界 -/

/-- 判死边界：本接口不产生 eV 绝对质量。 -/
def EvMassFromScaleBridge : Prop := False

theorem no_ev_mass_from_scale_bridge : ¬ EvMassFromScaleBridge := by
  intro h
  exact h

end ProjectionPhysics.MassScaleBridge
