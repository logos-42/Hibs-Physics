-- ProjectionPhysics — NeutrinoRecombination：中微子读出重组
--
-- 目标：把“中微子 = 无散度隐环流；味/CP/质量/弱选择 = 环流的谱、取向、holonomy 读出”
-- 写成可编译的结构桥。这里不新增标准模型公设；只是把已证明的结构读出打包。
--
-- 已证：
--   1. 隐环流电中性；
--   2. 隐环流质量平方非负，正反同质量；
--   3. 正反态轻子号取向相反；
--   4. PMNS Jarlskog 在 CP 共轭下变号；
--   5. 纯规范 holonomy 的端点读出；闭合路径给 1；
--   6. holonomy 若要作为 CP/味读出，必须不是共轭不变量。
--
-- 边界：弱手征、三味谱、PMNS 数值、CP 数值、截面仍不是该模块推出的。

import Mathlib.Algebra.Group.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

import ProjectionPhysics.Explorations.NeutralHiddenOscillation
import ProjectionPhysics.Explorations.FlavourMassBasis
import ProjectionPhysics.Explorations.HiddenGaugeField

namespace ProjectionPhysics.NeutrinoRecombination

open ProjectionPhysics
open ProjectionPhysics.NeutralHiddenOscillation
open ProjectionPhysics.FlavourMassBasis
open ProjectionPhysics.HiddenGaugeField

variable {n : ℕ} [NeZero n]

/-- 中微子重组包：隐环流本体 + PMNS 读出。 -/
structure RecombinationPackage (n : ℕ) [NeZero n] where
  circulation : HiddenNeutrino n
  pmns : PMNSData

/-- 读出 1：电中性。 -/
theorem recombination_neutral (P : RecombinationPackage n) (i : Fin n) :
    divCycle P.circulation.hidden i = 0 :=
  hidden_neutral P.circulation i

/-- 读出 2：质量平方非负。 -/
theorem recombination_mass_nonneg (P : RecombinationPackage n) :
    0 ≤ hiddenMassSq P.circulation.hidden :=
  hidden_neutrino_mass_nonneg P.circulation

/-- 读出 3：正反态同质量。 -/
theorem recombination_anti_same_mass (P : RecombinationPackage n) :
    hiddenMassSq (antiHiddenNeutrino P.circulation).hidden =
      hiddenMassSq P.circulation.hidden :=
  anti_hidden_mass_sq P.circulation

/-- 读出 4：正反态轻子号取向相反。 -/
theorem recombination_anti_lepton_sign (P : RecombinationPackage n) :
    orientationSign (circulation (antiHiddenNeutrino P.circulation).hidden) =
      -orientationSign (circulation P.circulation.hidden) :=
  anti_hidden_lepton_sign P.circulation

/-- 读出 5：PMNS CP-odd 在复共轭下变号。 -/
theorem recombination_pmns_cp_flip (P : RecombinationPackage n) (a b i j : Fin 3) :
    jarlskog (starMatrix P.pmns.U) a b i j = -jarlskog P.pmns.U a b i j :=
  jarlskog_star P.pmns.U a b i j

/-- holonomy 共轭不变量：若所有共轭都不改变它，它不能给手性/CP 读出。 -/
def IsConjugationInvariant {G : Type} [Group G] (w : G) : Prop :=
  ∀ g : G, g⁻¹ * w * g = w

/-- holonomy 共轭读出存在的充要条件。 -/
def HasConjugationSignal {G : Type} [Group G] (w : G) : Prop :=
  ∃ g : G, g⁻¹ * w * g ≠ w

theorem hasConjugationSignal_iff {G : Type} [Group G] (w : G) :
    HasConjugationSignal w ↔ ¬ IsConjugationInvariant w := by
  constructor
  · rintro ⟨g, hg⟩ hinv
    exact hg (hinv g)
  · intro hnot
    by_contra hnone
    apply hnot
    intro g
    by_contra hg
    exact hnone ⟨g, hg⟩

/-- 纯规范闭合路径的 holonomy 读出为 1。 -/
theorem recombination_closed_pure_holonomy
    {V : Type} {d : ℕ} (L : Lattice V d) {G : Type} [Group G]
    (gphase : V → G) (v : V) (p : List (Fin d))
    (hclose : endpoint L v p = v) :
    holonomy L (pureConnection L gphase) v p = 1 := by
  rw [pureConnection_holonomy]
  rw [hclose]
  simp

/-- 重组边界：弱手征仍未由隐环流取向推出。 -/
theorem weak_chirality_readout_not_derived :
    ¬ WeakChiralityFromHiddenOrientation :=
  weak_chirality_not_from_hidden_orientation

end ProjectionPhysics.NeutrinoRecombination
