-- ProjectionPhysics — QuantumBranching：双缝、退相干与多分支 Born 等价
--
-- 本模块只形式化有限维线性代数/概率代数内核：
--   1. 单位相位振幅 φ 的模方为 1；
--   2. 两相位振幅叠加强度 = 2 + 2cos(φ−ψ)；
--   3. 哪条缝信息用退相干参数 η 表示：交叉项乘 η；η=1 完全相干，
--      η=0 完全退相干，条纹消失；
--   4. Born 权重给出归一化概率；
--   5. 多分支表示与坍缩表示给出相同概率分布和期望值。
--
-- 说明：Lean 证明的是“若采用这个有限维模型，则这些等式成立”。
-- “多重宇宙是否存在”是解释层，不由本模块推出。

import Mathlib

import ProjectionPhysics.Explorations.DoubleSlit

noncomputable section

namespace ProjectionPhysics.QuantumBranching

open ProjectionPhysics.DoubleSlit

/-! ### QB1. 单位相位振幅与双缝干涉项 -/

/-- 单位相位振幅：相位 φ 对应复平面单位圆上的点。 -/
def phaseAmplitude (φ : ℝ) : ℂ :=
  ⟨Real.cos φ, Real.sin φ⟩

theorem phaseAmplitude_normSq (φ : ℝ) :
    Complex.normSq (phaseAmplitude φ) = 1 := by
  simp [phaseAmplitude, Complex.normSq]
  nlinarith [Real.sin_sq_add_cos_sq φ]

theorem phaseAmplitude_cross_re (φ ψ : ℝ) :
    (phaseAmplitude φ * star (phaseAmplitude ψ)).re = Real.cos (φ - ψ) := by
  simp [phaseAmplitude, Complex.mul_re, Real.cos_sub]

theorem two_phase_intensity (φ ψ : ℝ) :
    Complex.normSq (phaseAmplitude φ + phaseAmplitude ψ) =
      2 + 2 * Real.cos (φ - ψ) := by
  rw [two_wave_intensity_split]
  rw [phaseAmplitude_normSq, phaseAmplitude_normSq, phaseAmplitude_cross_re]
  ring

/-! ### QB2. 哪条缝信息 = 干涉项乘退相干参数 -/

/-- 带退相干参数 η 的两路径强度：
    η=1 保留完全干涉；η=0 表示路径信息完全可区分，交叉项消失。 -/
def whichWayProbability (a b : ℂ) (η : ℝ) : ℝ :=
  Complex.normSq a + Complex.normSq b
    + 2 * η * (a * star b).re

theorem coherent_whichWayProbability (a b : ℂ) :
    whichWayProbability a b 1 = Complex.normSq (a + b) := by
  unfold whichWayProbability
  rw [two_wave_intensity_split]
  ring

theorem decohered_whichWayProbability (a b : ℂ) :
    whichWayProbability a b 0 = Complex.normSq a + Complex.normSq b := by
  simp [whichWayProbability]

theorem two_phase_whichWay (φ ψ η : ℝ) :
    whichWayProbability (phaseAmplitude φ) (phaseAmplitude ψ) η =
      2 + 2 * η * Real.cos (φ - ψ) := by
  unfold whichWayProbability
  rw [phaseAmplitude_normSq, phaseAmplitude_normSq, phaseAmplitude_cross_re]
  ring

theorem decoherence_kills_fringes (φ ψ : ℝ) :
    whichWayProbability (phaseAmplitude φ) (phaseAmplitude ψ) 0 = 2 := by
  rw [two_phase_whichWay]
  ring

/-! ### QB3. Born 权重 -/

def bornDenominator (a b : ℂ) : ℝ :=
  Complex.normSq a + Complex.normSq b

def bornA (a b : ℂ) : ℝ :=
  Complex.normSq a / bornDenominator a b

def bornB (a b : ℂ) : ℝ :=
  Complex.normSq b / bornDenominator a b

theorem bornDenominator_nonneg (a b : ℂ) :
    0 ≤ bornDenominator a b := by
  unfold bornDenominator
  exact add_nonneg (Complex.normSq_nonneg a) (Complex.normSq_nonneg b)

theorem born_weights_sum (a b : ℂ) (hden : bornDenominator a b ≠ 0) :
    bornA a b + bornB a b = 1 := by
  unfold bornDenominator at hden
  unfold bornA bornB bornDenominator
  field_simp [hden]
  ring

/-! ### QB4. 多分支表示与坍缩表示同预测 -/

structure BranchWorlds where
  probA : ℝ
  probB : ℝ

structure CollapseOutcome where
  probA : ℝ
  probB : ℝ

def branchWorldsOf (a b : ℂ) : BranchWorlds :=
  ⟨bornA a b, bornB a b⟩

def collapseOutcomeOf (a b : ℂ) : CollapseOutcome :=
  ⟨bornA a b, bornB a b⟩

theorem branchWorlds_eq_collapseOutcome (a b : ℂ) :
    (branchWorldsOf a b).probA = (collapseOutcomeOf a b).probA ∧
    (branchWorldsOf a b).probB = (collapseOutcomeOf a b).probB := by
  constructor <;> rfl

def branchExpectation (a b : ℂ) (vA vB : ℝ) : ℝ :=
  bornA a b * vA + bornB a b * vB

def collapseExpectation (a b : ℂ) (vA vB : ℝ) : ℝ :=
  bornA a b * vA + bornB a b * vB

theorem branch_expectation_eq_collapse_expectation (a b : ℂ) (vA vB : ℝ) :
    branchExpectation a b vA vB = collapseExpectation a b vA vB := by
  rfl

end ProjectionPhysics.QuantumBranching
