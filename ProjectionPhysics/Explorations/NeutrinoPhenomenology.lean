-- ProjectionPhysics — NeutrinoPhenomenology：中微子已知性质的最小可证骨架
--
-- leo（2026-11-30）：补全上一模块的未证明面，要求「符合现有中微子的性质，且新解释有可能」。
-- 本模块不把标准模型塞进仓库；它只把四类可核对性质写成**显式输入 + 可证后果**：
--   ① 电中性：ν/ν̄ 的 electric charge（散度）为 0；
--   ② 弱手征：左旋中微子与右旋反中微子参与弱过程，右旋中微子/左旋反中微子不参与；
--   ③ 轻子号：ν 与 ν̄ 由 leptonSign 区分，而非由电散度区分；
--   ④ 质量与振荡：隐纤维左右混合给质量平方，控制两味振荡振幅与相位。
--
-- 输入面（明写，不冒充定理）：
--   NP-A WeakHandedness / leptonSign 是附加标签，不是 q=div C 的推论。
--   NP-B HiddenMixing.coupling / baseMass 是质量机制输入。
--   NP-C Oscillation 的 theta / mass squares / baseline / energy 是现象学输入。
--
-- 可证后果：
--   NP1 ν/ν̄ 中性；反电子态保持中性；leptonSign 能区分而 q 不能。
--   NP2 weakAllowed 对 (L,+1) 与 (R,-1) 为真，对 (R,+1)/(L,-1) 为假。
--   NP3 antiState 是对合，并把 νL 映到 antiνR。
--   NP4 massSq ≥ 0；在 baseMass≠0 下 massSq=0 ⟺ coupling=0。
--   NP5 零混合/质量退化 ⟹ 两味振荡概率为 0。
--   NP6 同一 hidden mixing 同时关掉质量与振荡：无混合模型给 m=0 且 P=0。
--
-- 诚实边界：
--   本模块是结构现象学骨架。它不推导 PMNS 矩阵、CP 相位、精确质量值或实验截面；
--   νL/νR 的 hidden handedness 与弱手征是不同层：前者是结构标签，后者是输入选择。

import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import ProjectionPhysics.Explorations.NeutrinoHiddenFiber

namespace ProjectionPhysics.NeutrinoPhenomenology

open ProjectionPhysics
open ProjectionPhysics.NeutrinoHiddenFiber
open ProjectionPhysics.VibrationStatistics

/-! ### NP1. 弱手性与轻子号状态 -/

/-- 弱相互作用手征标签（输入层，不等于电散度）。 -/
inductive WeakHandedness where
  | left | right
  deriving DecidableEq

def flipHandedness : WeakHandedness → WeakHandedness
  | .left => .right
  | .right => .left

/-- 中微子状态 = 结构激发 + 轻子号 + 弱手征。 -/
@[ext]
structure NeutrinoState where
  e : Excitation
  leptonSign : ℤ
  weakHandedness : WeakHandedness

/-- 弱过程允许规则：左中微子、右反中微子；与现有中微子性质同形。 -/
def weakAllowed (s : NeutrinoState) : Prop :=
  (s.weakHandedness = .left ∧ s.leptonSign = 1) ∨
  (s.weakHandedness = .right ∧ s.leptonSign = -1)

noncomputable def nuL : NeutrinoState :=
  { e := neutrinoLeft, leptonSign := 1, weakHandedness := .left }

noncomputable def nuR : NeutrinoState :=
  { e := neutrinoRight, leptonSign := 1, weakHandedness := .right }

noncomputable def antiNuR : NeutrinoState :=
  { e := neutrinoRight, leptonSign := -1, weakHandedness := .right }

noncomputable def antiNuL : NeutrinoState :=
  { e := neutrinoLeft, leptonSign := -1, weakHandedness := .left }

theorem weakAllowed_nuL : weakAllowed nuL := by
  simp [weakAllowed, nuL]

theorem not_weakAllowed_nuR : ¬ weakAllowed nuR := by
  simp [weakAllowed, nuR]

theorem weakAllowed_antiNuR : weakAllowed antiNuR := by
  simp [weakAllowed, antiNuR]

theorem not_weakAllowed_antiNuL : ¬ weakAllowed antiNuL := by
  simp [weakAllowed, antiNuL]

theorem nuL_neutral : IsNeutral nuL.e := by
  simpa [nuL] using neutrinoLeft_neutral

theorem antiNuR_neutral : IsNeutral antiNuR.e := by
  simpa [antiNuR] using neutrinoRight_neutral

/-- ν 与 ν̄ 的轻子号相反，所以即使散度相同也可读出差。 -/
theorem nuL_antiNuR_same_divergence :
    nuL.e.divergence = antiNuR.e.divergence := by
  norm_num [nuL, antiNuR, neutrinoLeft, neutrinoRight, neutrinoLike]

theorem nuL_antiNuR_opposite_leptonSign :
    nuL.leptonSign = -antiNuR.leptonSign := by
  norm_num [nuL, antiNuR]

/-! ### NP2. 反粒子态：轻子号翻转 + 隐相位共轭 + 弱手征翻转 -/

noncomputable def conjugateExcitation (e : Excitation) : Excitation :=
  { e with hiddenPhase := conjugatePhase e.hiddenPhase }

noncomputable def antiState (s : NeutrinoState) : NeutrinoState :=
  { e := conjugateExcitation s.e
    leptonSign := -s.leptonSign
    weakHandedness := flipHandedness s.weakHandedness }

theorem antiState_nuL : antiState nuL = antiNuR := by
  ext <;> simp [antiState, nuL, antiNuR, conjugateExcitation,
    neutrinoLeft, neutrinoRight, neutrinoLike, conjugatePhase, flipHandedness]

theorem antiState_antiNuR : antiState antiNuR = nuL := by
  ext <;> simp [antiState, nuL, antiNuR, conjugateExcitation,
    neutrinoLeft, neutrinoRight, neutrinoLike, conjugatePhase, flipHandedness]

theorem antiState_involutive (s : NeutrinoState) : antiState (antiState s) = s := by
  ext <;> simp [antiState, conjugateExcitation, conjugatePhase, flipHandedness]
  cases s.weakHandedness <;> rfl

/-- 弱允许性在反粒子变换下保持：νL 允许 ⟺ antiνR 允许。 -/
theorem weakAllowed_anti_iff (s : NeutrinoState) :
    weakAllowed s ↔ weakAllowed (antiState s) := by
  cases s with
  | mk e l w =>
      cases w
      · simp [weakAllowed, antiState, flipHandedness]
      · simp [weakAllowed, antiState, flipHandedness]
        constructor <;> intro h <;> linarith

/-! ### NP3. 隐左右混合 → 质量平方 -/

/-- 隐纤维左右混合机制：coupling 与 baseMass 是输入。 -/
structure HiddenMixing where
  coupling : ℝ
  baseMass : ℝ

/-- 质量平方由左右隐相位混合给出。 -/
def massSq (m : HiddenMixing) : ℝ :=
  m.coupling ^ 2 * m.baseMass ^ 2

theorem massSq_nonneg (m : HiddenMixing) : 0 ≤ massSq m := by
  unfold massSq
  exact mul_nonneg (sq_nonneg m.coupling) (sq_nonneg m.baseMass)

theorem massSq_eq_zero_iff (m : HiddenMixing) :
    massSq m = 0 ↔ m.coupling = 0 ∨ m.baseMass = 0 := by
  unfold massSq
  constructor
  · intro h
    rcases mul_eq_zero.mp h with hc | hb
    · left
      exact sq_eq_zero_iff.mp hc
    · right
      exact sq_eq_zero_iff.mp hb
  · rintro (hc | hb)
    · simp [hc]
    · simp [hb]

theorem massless_iff_no_mixing {m : HiddenMixing} (hb : m.baseMass ≠ 0) :
    massSq m = 0 ↔ m.coupling = 0 := by
  rw [massSq_eq_zero_iff]
  constructor
  · rintro (hc | hb0)
    · exact hc
    · exact False.elim (hb hb0)
  · intro hc
    exact Or.inl hc

/-! ### NP4. 两味振荡：振幅来自混合角，相位来自质量平方差 -/

structure Oscillation where
  theta : ℝ
  m1sq : ℝ
  m2sq : ℝ
  baseline : ℝ
  energy : ℝ

def deltaMassSq (o : Oscillation) : ℝ := o.m2sq - o.m1sq

noncomputable def oscPhase (o : Oscillation) : ℝ :=
  deltaMassSq o * o.baseline / (4 * o.energy)

/-- 两味振荡概率的标准骨架。 -/
noncomputable def oscProb (o : Oscillation) : ℝ :=
  (Real.sin (2 * o.theta)) ^ 2 * (Real.sin (oscPhase o)) ^ 2

theorem no_osc_zero_mixing {o : Oscillation} (h : Real.sin (2 * o.theta) = 0) :
    oscProb o = 0 := by
  simp [oscProb, h]

theorem no_osc_degenerate {o : Oscillation} (h : o.m1sq = o.m2sq) :
    oscProb o = 0 := by
  simp [oscProb, oscPhase, deltaMassSq, h]

/-! ### NP5. 新解释骨架：同一 hidden mixing 同时给质量与振荡振幅 -/

structure HiddenNeutrinoModel where
  mixing : HiddenMixing
  osc : Oscillation
  theta_is_coupling : osc.theta = mixing.coupling

theorem no_hidden_mixing_no_mass_no_osc
    (M : HiddenNeutrinoModel) (hb : M.mixing.baseMass ≠ 0)
    (h : M.mixing.coupling = 0) :
    massSq M.mixing = 0 ∧ oscProb M.osc = 0 := by
  constructor
  · exact (massless_iff_no_mixing hb).2 h
  · have htheta : Real.sin (2 * M.osc.theta) = 0 := by
      rw [M.theta_is_coupling, h]
      norm_num
    exact no_osc_zero_mixing htheta

end ProjectionPhysics.NeutrinoPhenomenology
