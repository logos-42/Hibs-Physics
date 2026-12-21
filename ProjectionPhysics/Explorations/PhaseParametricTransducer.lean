-- ProjectionPhysics — PhaseParametricTransducer：相位参量换能器的阈值与能量账本（PPT1–PPT10）
--
-- 把 PPT-1 控制板文档里的判据写成可编译内核，不引入新物理：
--   PPT1  参量阈值 h > 4γ/ω0 = 2/Q；
--   PPT2  品质因子 Q = ω0/(2γ) 时两阈值严格相等；
--   PPT3  R_ci 判据 r > 3σ；
--   PPT4  纯相位平移不改变 R_ci（复用 PhaseToMuTransducer）；
--   PPT5  开/关对照通过 ⇔ μ 改变；纯平移必失败；
--   PPT6  能量账本 W_out ≤ W_pump + ΔU_nonEq；
--   PPT7  平衡态（ΔU_nonEq=0）净输出不可能超过泵浦；
--   PPT8  零泵浦平衡态净输出 ≤ 0（零点能不能持续净取能）；
--   PPT9  未达阈值只能得 h ≤ 4γ/ω0，不能反推证伪 H1；
--   PPT10 判决分支互斥：达标且账本闭合 vs 未达标。
--
-- 复用 PhaseToMuTransducer.rci / RciBenchPair，不重复定义。
-- 诚实边界：本模块不证明 θ→μ 本体存在，不给实验数值，不证明能量机器可行。

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

import ProjectionPhysics.Explorations.FlowStateSpace
import ProjectionPhysics.Explorations.PhaseToMuTransducer

namespace ProjectionPhysics.PhaseParametricTransducer

open ProjectionPhysics
open ProjectionPhysics.FlowStateSpace
open ProjectionPhysics.PhaseToMuTransducer

/-- PPT1：参量调制达阈值，h > 4γ/ω0。 -/
def parametricThreshold (h γ ω0 : ℝ) : Prop := h > 4 * γ / ω0

/-- 品质因子（模型选择）：Q = ω0 / (2γ)。 -/
noncomputable def qualityFactor (ω0 γ : ℝ) : ℝ := ω0 / (2 * γ)

/-- 用 Q 表达的同一阈值：h > 2/Q。 -/
def qualityFactorThreshold (h Q : ℝ) : Prop := h > 2 / Q

/-- PPT2：ω0>0、γ>0 时 2/Q = 4γ/ω0，两个阈值严格等价。 -/
theorem two_div_qualityFactor_eq (ω0 γ : ℝ) (hω0 : ω0 ≠ 0) (hγ : γ ≠ 0) :
    2 / qualityFactor ω0 γ = 4 * γ / ω0 := by
  unfold qualityFactor
  have h2γ : 2 * γ ≠ 0 := mul_ne_zero (by norm_num) hγ
  have hq : ω0 / (2 * γ) ≠ 0 := div_ne_zero hω0 h2γ
  field_simp [h2γ, hq]
  ring

theorem threshold_iff_qualityThreshold (h γ ω0 : ℝ) (hω0 : ω0 ≠ 0) (hγ : γ ≠ 0) :
    parametricThreshold h γ ω0 ↔
      qualityFactorThreshold h (qualityFactor ω0 γ) := by
  unfold parametricThreshold qualityFactorThreshold
  rw [two_div_qualityFactor_eq ω0 γ hω0 hγ]

/-- PPT3：R_ci 判决阈值（文档口径 3σ）。 -/
def rciCriterion (r σ : ℝ) : Prop := r > 3 * σ

/-- σ≥0 时 r>3σ ⇒ r>0。 -/
theorem rciCriterion_pos (r σ : ℝ) (hσ : 0 ≤ σ) (hr : rciCriterion r σ) : 0 < r := by
  unfold rciCriterion at hr
  nlinarith

/-- PPT4：纯相位平移不改变 R_ci（直接复用）。 -/
theorem phaseShiftDoesNotChangeR (s : FlowState) (φ : ℝ) :
    rci (shiftPhase s φ).mu = rci s.mu := by
  exact shiftPhase_rci_eq s φ

/-- PPT5：开/关对照通过 ⇔ μ 改变（复用 bench 判据）。 -/
theorem ppt_bench_pass_iff_mu_change (P : RciBenchPair) :
    P.pass ↔ P.on.mu ≠ P.off.mu := by
  exact PhaseToMuTransducer.bench_pass_iff_mu_change P

/-- 纯平移作为驱动时 bench 必失败。 -/
theorem ppt_pure_phase_shift_bench_fails (s : FlowState) (φ : ℝ) (hμ : s.mu < 1) :
    ¬ ({ off := s, on := shiftPhase s φ,
          off_lt_one := hμ, on_lt_one := by simpa using hμ } : RciBenchPair).pass := by
  exact PhaseToMuTransducer.pure_phase_shift_bench_fails s φ hμ

/-- PPT6：能量账本。W_out ≤ W_pump + ΔU_nonEq。 -/
def energyLedger (wOut wPump nonEq : ℝ) : Prop := wOut ≤ wPump + nonEq

/-- PPT7：平衡态（无外部非平衡自由能）净输出不超过泵浦。 -/
theorem equilibrium_output_le_pump (wOut wPump : ℝ)
    (h : energyLedger wOut wPump 0) : wOut ≤ wPump := by
  unfold energyLedger at h
  simpa using h

/-- PPT8：零泵浦平衡态净输出 ≤ 0 —— 平衡态真空零点能不能持续净取能。 -/
theorem zero_pump_equilibrium_nonpositive (wOut : ℝ)
    (h : energyLedger wOut 0 0) : wOut ≤ 0 := by
  unfold energyLedger at h
  simpa using h

/-- 严格净增益要求非平衡项为严格正。 -/
theorem strict_gain_requires_nonEquilibrium (wOut wPump nonEq : ℝ)
    (h : energyLedger wOut wPump nonEq) (hgain : wPump < wOut) : 0 < nonEq := by
  unfold energyLedger at h
  linarith

/-- PPT9：未达阈值只能得到 h ≤ 4γ/ω0；不反推证伪 H1。 -/
theorem subthreshold_only_gives_bound (h γ ω0 : ℝ)
    (hnot : ¬ parametricThreshold h γ ω0) : h ≤ 4 * γ / ω0 := by
  unfold parametricThreshold at hnot
  exact le_of_not_gt hnot

/-- 若显式假设「R_ci 达标必须已达参量阈值」，则未达阈值 ⇒ R_ci 未达标。
    这是接口条件式命题，物理桥接 unproven；不假设时不得由此反推证伪 H1。 -/
theorem subthreshold_fails_given_bridge (h γ ω0 r σ : ℝ)
    (hbridge : rciCriterion r σ → parametricThreshold h γ ω0)
    (hnot : ¬ parametricThreshold h γ ω0) : ¬ rciCriterion r σ := by
  intro hr
  exact hnot (hbridge hr)

/-- PPT10：达标 + 账本闭合 与 未达标 互斥。 -/
theorem reached_and_not_reached_exclusive (h γ ω0 : ℝ)
    (hok : parametricThreshold h γ ω0) (hnot : ¬ parametricThreshold h γ ω0) : False :=
  hnot hok

end ProjectionPhysics.PhaseParametricTransducer
