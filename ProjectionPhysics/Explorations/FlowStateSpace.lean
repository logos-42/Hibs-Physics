-- ProjectionPhysics — FlowStateSpace：把态空间写成本体的一部分
--
-- leo（2026-11-30）：不先加粒子名词，先把仓库已有对象组织成可推理的态空间。
--
-- 本体面：
--   FlowState = (C, hiddenPhase, mu)
--     C           : 空间流场（MaxwellSpace 的 SpaceField，1+1 差分骨架）
--     hiddenPhase : 隐纤维相位（VibrationStatistics 的闭合类型）
--     mu          : 抹平进度 / 质量取消状态（MUFC/AMC1）
--
-- 本模块只做「干净底座」：
--   FS1 电荷散度种子 q = Dx C 是导出量；
--   FS2 C↦−C 是态上的对合，q↦−q，隐相位与 mu 不变；
--   FS3 相位平移保持闭合统计类型；
--   FS4 μ 更新是态更新，0/1 两端可证；
--   FS5 neutrino-like / photon-like 是态类，不是新粒子名词；
--   FS6 态类在流动反向下保持，且 neutrino-like 态不带电。
--
-- 诚实边界：
--   这里没有引入 Hilbert space、规范群、PMNS、质量数值或散射规则。
--   态空间是所有后续解释的本体底座，不是标准模型态空间的替身。

import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import ProjectionPhysics.Explorations.MaxwellSpace
import ProjectionPhysics.Explorations.VibrationStatistics

namespace ProjectionPhysics.FlowStateSpace

open ProjectionPhysics
open ProjectionPhysics.VibrationStatistics

/-! ### FS1. 态空间与导出电荷 -/

/-- 最小本体态：空间流 + 隐纤维相位 + 抹平进度。 -/
@[ext]
structure FlowState where
  C : SpaceField
  hiddenPhase : ℝ → ℂ
  mu : ℝ

/-- 电荷散度种子：在 1+1 差分骨架中用 Dx C 表示 q=div C。 -/
def chargeSeed (s : FlowState) (t x : ℤ) : ℝ :=
  Dx s.C t x

/-- 中性判定：局部散度为零。 -/
def NeutralAt (s : FlowState) (t x : ℤ) : Prop :=
  chargeSeed s t x = 0

/-- 带电判定：局部散度等于给定电荷值。 -/
def ChargedAt (s : FlowState) (t x : ℤ) (q : ℝ) : Prop :=
  chargeSeed s t x = q

/-! ### FS2. 流动反向：态上的对合 -/

/-- 流动反向只取 C↦−C；隐相位和 mu 不动。 -/
def reverseFlow (s : FlowState) : FlowState :=
  { s with C := fun t x => -s.C t x }

@[simp] theorem reverseFlow_C (s : FlowState) (t x : ℤ) :
    (reverseFlow s).C t x = -s.C t x := rfl

@[simp] theorem reverseFlow_hiddenPhase (s : FlowState) :
    (reverseFlow s).hiddenPhase = s.hiddenPhase := rfl

@[simp] theorem reverseFlow_mu (s : FlowState) :
    (reverseFlow s).mu = s.mu := rfl

/-- 反向两次回到原态。 -/
theorem reverseFlow_involutive (s : FlowState) :
    reverseFlow (reverseFlow s) = s := by
  ext <;> simp [reverseFlow]

/-- 反向使散度电荷变号。 -/
theorem chargeSeed_reverse (s : FlowState) (t x : ℤ) :
    chargeSeed (reverseFlow s) t x = -chargeSeed s t x := by
  unfold chargeSeed reverseFlow Dx
  ring

/-- 中性在反向下保持。 -/
theorem neutralAt_reverse {s : FlowState} (h : NeutralAt s t x) :
    NeutralAt (reverseFlow s) t x := by
  unfold NeutralAt at h ⊢
  rw [chargeSeed_reverse, h]
  norm_num

/-! ### FS3. 隐相位平移保持闭合统计类型 -/

/-- 相位平移：θ ↦ θ + φ；只移动隐相位，不动 C/mu。 -/
def shiftPhase (s : FlowState) (φ : ℝ) : FlowState :=
  { s with hiddenPhase := fun θ => s.hiddenPhase (θ + φ) }

theorem shiftPhase_closure {s : FlowState} {σ : ℂ}
    (h : ClosureFactor s.hiddenPhase σ) (φ : ℝ) :
    ClosureFactor (shiftPhase s φ).hiddenPhase σ := by
  intro θ
  dsimp [shiftPhase]
  convert h (θ + φ) using 2
  ring

theorem shiftPhase_preserves_bosonic {s : FlowState}
    (h : IsBosonicF s.hiddenPhase) (φ : ℝ) :
    IsBosonicF (shiftPhase s φ).hiddenPhase := by
  simpa [IsBosonicF] using shiftPhase_closure h φ

theorem shiftPhase_preserves_fermionic {s : FlowState}
    (h : IsFermionicF s.hiddenPhase) (φ : ℝ) :
    IsFermionicF (shiftPhase s φ).hiddenPhase := by
  simpa [IsFermionicF] using shiftPhase_closure h φ

/-! ### FS4. μ 是态更新，不是外部参数 -/

/-- MUFC 一步更新：μ ↦ μ + η(1−μ)。 -/
def updateMu (s : FlowState) (η : ℝ) : FlowState :=
  { s with mu := s.mu + η * (1 - s.mu) }

@[simp] theorem updateMu_mu (s : FlowState) (η : ℝ) :
    (updateMu s η).mu = s.mu + η * (1 - s.mu) := rfl

theorem updateMu_zero (s : FlowState) : (updateMu s 0).mu = s.mu := by
  simp [updateMu]

theorem updateMu_one (s : FlowState) : (updateMu s 1).mu = 1 := by
  simp [updateMu]

/-- 引力/质量响应因子来自 μ。 -/
def massFactor (s : FlowState) : ℝ := 1 - s.mu

@[simp] theorem massFactor_reverse (s : FlowState) :
    massFactor (reverseFlow s) = massFactor s := by
  simp [massFactor, reverseFlow]

/-! ### FS5. 态类：不是粒子名词，而是态上的判据 -/

/-- 全局中性态类。 -/
def GloballyNeutral (s : FlowState) : Prop :=
  ∀ t x : ℤ, NeutralAt s t x

/-- photon-like 态类：零散度 + 玻色型隐相位。 -/
def PhotonLikeState (s : FlowState) : Prop :=
  GloballyNeutral s ∧ IsBosonicF s.hiddenPhase

/-- neutrino-like 态类：零散度 + 费米型隐相位。 -/
def NeutrinoLikeState (s : FlowState) : Prop :=
  GloballyNeutral s ∧ IsFermionicF s.hiddenPhase

theorem globallyNeutral_reverse {s : FlowState} (h : GloballyNeutral s) :
    GloballyNeutral (reverseFlow s) := by
  intro t x
  exact neutralAt_reverse (h t x)

/-- Neutrino-like 是 C-even 态类：反向后仍是 neutrino-like。 -/
theorem neutrinoLikeState_reverse_iff (s : FlowState) :
    NeutrinoLikeState (reverseFlow s) ↔ NeutrinoLikeState s := by
  constructor
  · intro h
    constructor
    · intro t x
      have hz := h.1 t x
      unfold NeutralAt at hz ⊢
      rw [chargeSeed_reverse] at hz
      linarith
    · simpa [reverseFlow] using h.2
  · intro h
    constructor
    · exact globallyNeutral_reverse h.1
    · simpa [reverseFlow] using h.2

/-- photon-like 同样是 C-even 态类。 -/
theorem photonLikeState_reverse_iff (s : FlowState) :
    PhotonLikeState (reverseFlow s) ↔ PhotonLikeState s := by
  constructor
  · intro h
    constructor
    · intro t x
      have hz := h.1 t x
      unfold NeutralAt at hz ⊢
      rw [chargeSeed_reverse] at hz
      linarith
    · simpa [reverseFlow] using h.2
  · intro h
    constructor
    · exact globallyNeutral_reverse h.1
    · simpa [reverseFlow] using h.2

/-! ### FS6. neutrino-like 态不带电 -/

theorem neutrinoLike_not_charged {s : FlowState} (h : NeutrinoLikeState s) :
    ¬ ∃ t x : ℤ, ChargedAt s t x 1 ∨ ChargedAt s t x (-1) := by
  rintro ⟨t, x, hc | hc⟩
  · have hz := h.1 t x
    unfold NeutralAt at hz
    unfold ChargedAt at hc
    linarith
  · have hz := h.1 t x
    unfold NeutralAt at hz
    unfold ChargedAt at hc
    linarith

/-- 同一 neutrino-like 态上，μ 更新不改变电荷和隐相位。 -/
theorem updateMu_preserves_charge_and_phase (s : FlowState) (η t x θ) :
    chargeSeed (updateMu s η) t x = chargeSeed s t x ∧
    (updateMu s η).hiddenPhase θ = s.hiddenPhase θ := by
  simp [updateMu, chargeSeed]

end ProjectionPhysics.FlowStateSpace
