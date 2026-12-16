-- ProjectionPhysics — PESBranchSuccessDimension：分支依赖下的最小检索维度刻画
--
-- 上一轮证明：互斥分支只需 d=1，r 个分支同时成功需 d≥r。
-- 本轮给出完整刻画：对任意分支成功关系 success : State → Fin r → Prop，
-- 令 successCount(s) = |{b : Fin r // success s b}| 为该状态同时可成功的分支数。
-- 则：
--   1. 任意检索模型 H 都满足 successCount(H.branchSuccessful, s) ≤ d；
--   2. 若所有状态 successCount(s) ≤ k，则可构造 d=k 的检索模型
--      pointAt s 编码该状态的成功标签集合（坐标 i 读出标签或 none）。
-- 因此允许按依赖图/冲突关系改变成功集合时，最小检索维度恰是
--   max_s |{同时成功分支}|.
--
-- 不证明 P=NP、图灵机时间或自然分支结构。

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

import ProjectionPhysics.Explorations.PESMultiBranchRetrieval

namespace ProjectionPhysics.PESBranchSuccessDimension

open ProjectionPhysics.PESMultiBranchRetrieval

/-- 状态 s 同时可成功的分支数。 -/
noncomputable def successCount {State : Type} {r : ℕ}
    (success : State → Fin r → Prop) (s : State) : ℕ := by
  classical
  exact Fintype.card {b : Fin r // success s b}

/-- 任意模型中，状态 s 的成功分支数不超过检索维度 d。 -/
theorem successCount_le_dim {State Point : Type} {r d : ℕ}
    (H : MultiBranchRetrieval State Point r d) (s : State) :
    successCount H.branchSuccessful s ≤ d := by
  classical
  let coord : {b : Fin r // H.branchSuccessful s b} → Fin d :=
    fun bsub => Classical.choose
      (H.retrieve_complete s bsub.1 bsub.2)
  have hcoord : ∀ bsub : {b : Fin r // H.branchSuccessful s b},
      H.retrieve (H.pointAt s) (coord bsub) = some bsub.1 := by
    intro bsub
    exact Classical.choose_spec
      (H.retrieve_complete s bsub.1 bsub.2)
  have hinj : Function.Injective coord := by
    intro x y hxy
    have hx := hcoord x
    have hy := hcoord y
    rw [hxy] at hx
    have hsome : (some x.1 : Option (Fin r)) = some y.1 := by
      calc
        (some x.1 : Option (Fin r)) =
            H.retrieve (H.pointAt s) (coord y) := by rw [hx]
        _ = some y.1 := hy
    exact Subtype.ext (Option.some.inj hsome)
  have hcard := Fintype.card_le_of_injective coord hinj
  simpa [successCount] using hcard

/-- 若每个状态的成功分支数不超过 k，则可构造 d=k 的检索模型。 -/
theorem exists_model_of_successCount_le {State : Type} {r k : ℕ}
    (success : State → Fin r → Prop)
    (hmax : ∀ s : State, successCount success s ≤ k) :
    ∃ H : MultiBranchRetrieval State (Fin k → Option (Fin r)) r k,
      ∀ s b, H.branchSuccessful s b ↔ success s b := by
  classical
  -- 对每个状态，把成功标签子类型枚举到 Fin k 的坐标中。
  let injOf : ∀ s : State, {b : Fin r // success s b} → Fin k :=
    fun s =>
      let e := Fintype.equivFin {b : Fin r // success s b}
      fun bsub =>
        let i := e bsub
        ⟨i.val, Nat.lt_of_lt_of_le i.isLt (hmax s)⟩
  have hinjOf : ∀ s : State, Function.Injective (injOf s) := by
    intro s x y hxy
    let e := Fintype.equivFin {b : Fin r // success s b}
    have hv0 : (injOf s x).val = (injOf s y).val := congrArg Fin.val hxy
    have hv : (e x).val = (e y).val := by
      simpa [injOf, e] using hv0
    exact e.injective (Fin.ext hv)
  let codeOf : State → Fin k → Option (Fin r) :=
    fun s i =>
      if h : ∃ bsub : {b : Fin r // success s b}, injOf s bsub = i then
        some (Classical.choose h).1
      else
        none
  have code_iff : ∀ s b,
      success s b ↔ ∃ i : Fin k, codeOf s i = some b := by
    intro s b
    constructor
    · intro hb
      let bsub : {b : Fin r // success s b} := ⟨b, hb⟩
      refine ⟨injOf s bsub, ?_⟩
      unfold codeOf
      have hex : ∃ c : {b : Fin r // success s b},
          injOf s c = injOf s bsub := ⟨bsub, rfl⟩
      rw [dif_pos hex]
      have hchoose : Classical.choose hex = bsub :=
        hinjOf s (Classical.choose_spec hex)
      have hval : (Classical.choose hex).1 = b := by
        rw [hchoose]
      rw [hval]
    · rintro ⟨i, hi⟩
      unfold codeOf at hi
      by_cases hex : ∃ c : {b : Fin r // success s b}, injOf s c = i
      · rw [dif_pos hex] at hi
        have hval : (Classical.choose hex).1 = b := Option.some.inj hi
        have hprop := (Classical.choose hex).2
        rw [hval] at hprop
        exact hprop
      · rw [dif_neg hex] at hi
        simp at hi
  refine ⟨{
    pointAt := codeOf
    retrieve := fun code i => code i
    branchSuccessful := success
    retrieve_sound := ?_
    retrieve_complete := ?_ }, ?_⟩
  · intro s i b h
    exact (code_iff s b).mpr ⟨i, h⟩
  · intro s b hb
    exact (code_iff s b).mp hb
  · intro s b
    rfl

/-- 精确刻画：存在某个状态成功关系实现 ⇔ 最大同时成功分支数不超过 k。 -/
theorem minimal_dimension_sharp {State : Type} {r k : ℕ}
    (success : State → Fin r → Prop) :
    (∃ H : MultiBranchRetrieval State (Fin k → Option (Fin r)) r k,
      ∀ s b, H.branchSuccessful s b ↔ success s b) ↔
      (∀ s : State, successCount success s ≤ k) := by
  constructor
  · rintro ⟨H, hHb⟩ s
    classical
    have hle := successCount_le_dim H s
    have hcount : successCount H.branchSuccessful s =
        successCount success s := by
      unfold successCount
      apply Fintype.card_congr
      exact
        { toFun := fun x =>
            ⟨x.1, (hHb s x.1).mp x.2⟩
          invFun := fun x =>
            ⟨x.1, (hHb s x.1).mpr x.2⟩
          left_inv := by intro x; rfl
          right_inv := by intro x; rfl }
    rw [hcount] at hle
    exact hle
  · intro hmax
    exact exists_model_of_successCount_le success hmax

/-- 边界：不证明 P=NP、图灵机时间或物理实现。 -/
def BranchSuccessDimensionImpliesPEqualsNP : Prop := False

theorem branch_success_dimension_not_p_eq_np :
    ¬ BranchSuccessDimensionImpliesPEqualsNP := by
  intro h
  exact h

end ProjectionPhysics.PESBranchSuccessDimension
