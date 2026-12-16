-- ProjectionPhysics — PESDefectSignalWindow：线性 defect→μ 的 3σ 可达窗口
--
-- 在线性模型 μ(p)=μ_base+cD(p) 且 μ_base=0 时：
--   R_ci>3σ 要求 cD(p)>τ(σ)=3σ/(1+3σ)
--   ⟹ D(p)>τ(σ)/c.
--
-- 若扫描最大缺陷 Dcap 满足 c·Dcap≤τ(σ)，则整个参数空间无 3σ 信号。
-- 若某点已有 3σ 信号，则必有 Dcap>τ(σ)/c，且 c>τ(σ)/Dcap。
--
-- 本模块只证明窗口/阈值，不证明真实 c、D(p) 或实验信号存在。

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

import ProjectionPhysics.Explorations.PESLinearDefectMu
import ProjectionPhysics.Explorations.RciDecisionRule

namespace ProjectionPhysics.PESDefectSignalWindow

open ProjectionPhysics
open ProjectionPhysics.MuSearchProtocol
open ProjectionPhysics.RciDecisionRule
open ProjectionPhysics.PESDefectSpectrum
open ProjectionPhysics.PESDefectMuAttack
open ProjectionPhysics.PESLinearDefectMu

/-- 缺陷谱的上界：所有参数点均满足 D(p)≤Dcap。 -/
def DefectCap (D : DefectSpectrum) (Dcap : ℝ) : Prop :=
  ∀ p : DriveParams, D p ≤ Dcap

/-- μ_base=0 时，线性模型就是 μ(p)=cD(p)。 -/
theorem linear_mu_eq_coupling_mul_of_base_zero {D : DefectSpectrum}
    (L : LinearDefectMuLaw D) (hbase : L.baseMu = 0) (p : DriveParams) :
    L.mu p = L.coupling * D p := by
  rw [L.mu_def p, hbase, zero_add]

/-- 线性模型下，有 3σ 信号当且仅当 cD(p) 超过 μ 的 3σ 阈值。 -/
theorem pass3σ_linear_iff {D : DefectSpectrum}
    (L : LinearDefectMuLaw D) (hbase : L.baseMu = 0)
    (p : DriveParams) {σ : ℝ} (hσ : 0 < σ) :
    Pass3σ (L.mu p) σ ↔ muThreshold3σ σ < L.coupling * D p := by
  rw [pass3σ_iff_mu_gt_threshold (L.mu_lt_one p) hσ]
  rw [linear_mu_eq_coupling_mul_of_base_zero L hbase p]

/-- 若某点过 3σ，则该点缺陷必须超过 τ(σ)/c。 -/
theorem defect_gt_threshold_div_coupling_of_pass3σ {D : DefectSpectrum}
    (L : LinearDefectMuLaw D) (hbase : L.baseMu = 0)
    {p : DriveParams} {σ : ℝ} (hσ : 0 < σ) (hcpos : 0 < L.coupling)
    (hpass : Pass3σ (L.mu p) σ) :
    muThreshold3σ σ / L.coupling < D p := by
  have hgt : muThreshold3σ σ < L.coupling * D p :=
    (pass3σ_linear_iff L hbase p hσ).1 hpass
  rw [div_lt_iff₀ hcpos]
  rw [mul_comm]
  exact hgt

/-- 若最大缺陷上界不过阈值，则全参数空间都没有 3σ 信号。 -/
theorem no_signal_of_cap_le_threshold {D : DefectSpectrum}
    (L : LinearDefectMuLaw D) (hbase : L.baseMu = 0)
    {σ Dcap : ℝ} (hσ : 0 < σ) (hc_nonneg : 0 ≤ L.coupling)
    (hcap : DefectCap D Dcap)
    (hsmall : L.coupling * Dcap ≤ muThreshold3σ σ) :
    ∀ p : DriveParams, ¬ Pass3σ (L.mu p) σ := by
  intro p hp
  have hgt : muThreshold3σ σ < L.coupling * D p :=
    (pass3σ_linear_iff L hbase p hσ).1 hp
  have hle : L.coupling * D p ≤ L.coupling * Dcap :=
    mul_le_mul_of_nonneg_left (hcap p) hc_nonneg
  linarith

/-- 若已有 3σ 信号，则扫描最大缺陷必须严格超过 τ(σ)/c。 -/
theorem signal_requires_defect_cap_gt_threshold_div_coupling
    {D : DefectSpectrum}
    (L : LinearDefectMuLaw D) (hbase : L.baseMu = 0)
    {p : DriveParams} {σ Dcap : ℝ} (hσ : 0 < σ)
    (hcpos : 0 < L.coupling) (hcap : DefectCap D Dcap)
    (hpass : Pass3σ (L.mu p) σ) :
    muThreshold3σ σ / L.coupling < Dcap := by
  have hD : muThreshold3σ σ / L.coupling < D p :=
    defect_gt_threshold_div_coupling_of_pass3σ L hbase hσ hcpos hpass
  have hle : D p ≤ Dcap := hcap p
  linarith

/-- 若已有 3σ 信号且 Dcap 为正，则耦合 c 必须超过 τ(σ)/Dcap。 -/
theorem signal_requires_coupling_gt_threshold_div_defect_cap
    {D : DefectSpectrum}
    (L : LinearDefectMuLaw D) (hbase : L.baseMu = 0)
    {p : DriveParams} {σ Dcap : ℝ} (hσ : 0 < σ)
    (hcpos : 0 < L.coupling) (hcap : DefectCap D Dcap)
    (hpass : Pass3σ (L.mu p) σ) :
    muThreshold3σ σ / Dcap < L.coupling := by
  have hτpos : 0 < muThreshold3σ σ := by
    unfold muThreshold3σ
    positivity
  have hDpos : 0 < D p := by
    have hD := defect_gt_threshold_div_coupling_of_pass3σ L hbase hσ hcpos hpass
    exact lt_trans (div_pos hτpos hcpos) hD
  have hDcapPos : 0 < Dcap := lt_of_lt_of_le hDpos (hcap p)
  have hgt : muThreshold3σ σ < L.coupling * D p :=
    (pass3σ_linear_iff L hbase p hσ).1 hpass
  have hle : L.coupling * D p ≤ L.coupling * Dcap :=
    mul_le_mul_of_nonneg_left (hcap p) (le_of_lt hcpos)
  have hlt : muThreshold3σ σ < L.coupling * Dcap := lt_of_lt_of_le hgt hle
  rw [div_lt_iff₀ hDcapPos]
  exact hlt

/-- 边界：不声明真实 c、D(p)、Dcap 或实验信号存在。 -/
def EmpiricalDefectSignalWindowExists : Prop := False

theorem empirical_defect_signal_window_not_asserted :
    ¬ EmpiricalDefectSignalWindowExists := by
  intro h
  exact h

end ProjectionPhysics.PESDefectSignalWindow
