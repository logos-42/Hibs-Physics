-- ProjectionPhysics — NeutrinoCorrespondence：PMNS/质量/振荡/CP 的对应字典
--
-- 第三层：把旧物理量放进流动态空间的对应字典。
--   可证：
--     · 同一隐混合同时关闭质量与两味振荡；
--     · CP 共轭使隐相位 CP-odd 变号；
--     · PMNS 的 Jarlskog 量在复共轭下变号。
--   边界：
--     · HiddenCP.phase 与 PMNS 的 Jarlskog 之间没有推出等式；
--       需要映射输入才能二者同一。

import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring
import ProjectionPhysics.Explorations.HiddenModeSpectrum
import ProjectionPhysics.Explorations.FlavourMassBasis
import ProjectionPhysics.Explorations.NeutrinoPhenomenology
import ProjectionPhysics.Explorations.NeutrinoNoGo

namespace ProjectionPhysics.NeutrinoCorrespondence

open ProjectionPhysics
open ProjectionPhysics.HiddenModeSpectrum
open ProjectionPhysics.FlavourMassBasis
open ProjectionPhysics.NeutrinoPhenomenology
open ProjectionPhysics.NeutrinoNoGo

/-- 中微子对应字典：旧量都作为结构槽位保留，但来源被分层标明。 -/
structure Correspondence where
  pmns : PMNSData
  massMode : MassMode
  mixing : HiddenMixing
  osc : Oscillation
  cp : HiddenCP
  theta_is_coupling : osc.theta = mixing.coupling

/-- 从对应字典取出已有的 HiddenNeutrinoModel。 -/
def toHiddenNeutrinoModel (N : Correspondence) : HiddenNeutrinoModel :=
  { mixing := N.mixing
    osc := N.osc
    theta_is_coupling := N.theta_is_coupling }

theorem zero_coupling_no_mass_no_osc
    (N : Correspondence) (hb : N.mixing.baseMass ≠ 0)
    (h : N.mixing.coupling = 0) :
    massSq N.mixing = 0 ∧ oscProb N.osc = 0 := by
  exact no_hidden_mixing_no_mass_no_osc (toHiddenNeutrinoModel N) hb h

theorem hidden_cp_odd_flips (N : Correspondence) :
    cpOdd (cpConjugateHidden N.cp) = -cpOdd N.cp := by
  exact cpOdd_flips N.cp

theorem pmns_jarlskog_flips (N : Correspondence) (a b i j : Fin 3) :
    jarlskog (starMatrix N.pmns.U) a b i j = -jarlskog N.pmns.U a b i j := by
  exact jarlskog_star N.pmns.U a b i j

/-- HiddenCP.phase 与 PMNS Jarlskog 的同一性没有被推出；这是显式输入缺口。 -/
def HiddenCPEqualsPMNSCP : Prop := False

theorem hidden_cp_not_identified_with_pmns_cp : ¬ HiddenCPEqualsPMNSCP := by
  intro h
  exact h

end ProjectionPhysics.NeutrinoCorrespondence
