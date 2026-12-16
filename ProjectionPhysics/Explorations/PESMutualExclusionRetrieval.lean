-- ProjectionPhysics — PESMutualExclusionRetrieval：互斥分支把检索维度降到 1
--
-- 上一轮得到：同一状态 r 个分支同时成功 ⇒ d≥r，且 d=r 可达。
-- 本轮攻击“分支总数决定维度”的误读：
--   1. 若某状态有两个不同分支同时成功，则 d≥2；
--   2. 反之，若每个状态至多一个分支成功，则 d=1 足够：
--      Point = Option (Fin r)，单坐标直接承载“唯一成功标签或 none”。
--   3. 因此任何 d=1 模型都自动满足互斥性；d 的下界取决于“同时成功分支数”，
--      不是标签总数 r。
--
-- 不证明 P=NP、图灵机时间或物理实现。

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

import ProjectionPhysics.Explorations.PESMultiBranchRetrieval

namespace ProjectionPhysics.PESMutualExclusionRetrieval

open ProjectionPhysics.PESMultiBranchRetrieval

/-- 某状态有两个不同分支同时成功 ⇒ d≥2。 -/
theorem two_distinct_branches_dim_ge_two {State Point : Type} {r d : ℕ}
    (H : MultiBranchRetrieval State Point r d)
    (s : State) {b c : Fin r} (hbc : b ≠ c)
    (hb : H.branchSuccessful s b) (hc : H.branchSuccessful s c) :
    2 ≤ d := by
  classical
  let ib : Fin d := Classical.choose (H.retrieve_complete s b hb)
  let ic : Fin d := Classical.choose (H.retrieve_complete s c hc)
  have hib : H.retrieve (H.pointAt s) ib = some b :=
    Classical.choose_spec (H.retrieve_complete s b hb)
  have hic : H.retrieve (H.pointAt s) ic = some c :=
    Classical.choose_spec (H.retrieve_complete s c hc)
  have hne : ib ≠ ic := by
    intro h
    have hsome : (some b : Option (Fin r)) = some c := by
      calc
        (some b : Option (Fin r)) = H.retrieve (H.pointAt s) ib := hib.symm
        _ = H.retrieve (H.pointAt s) ic := by rw [h]
        _ = some c := hic
    exact hbc (Option.some.inj hsome)
  let twoCoord : Fin 2 → Fin d := fun i =>
    if i = (0 : Fin 2) then ib else ic
  have hinj : Function.Injective twoCoord := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [twoCoord]
  have hcard := Fintype.card_le_of_injective twoCoord hinj
  simpa using hcard

/-- 单坐标互斥模型：状态携带唯一成功标签（或 none），坐标 0 直接读出。 -/
def optionBranchModel (State : Type) (r : ℕ)
    (success : State → Option (Fin r)) :
    MultiBranchRetrieval State (Option (Fin r)) r 1 where
  pointAt := success
  retrieve := fun p _ => p
  branchSuccessful := fun s b => success s = some b
  retrieve_sound := by
    intro s i b h
    simpa using h
  retrieve_complete := by
    intro s b h
    exact ⟨0, by simpa using h⟩

/-- 单坐标互斥模型里，每个状态至多一个分支可成功。 -/
theorem optionBranchModel_at_most_one {State : Type} {r : ℕ}
    (success : State → Option (Fin r)) (s : State) {b c : Fin r}
    (hb : (optionBranchModel State r success).branchSuccessful s b)
    (hc : (optionBranchModel State r success).branchSuccessful s c) :
    b = c := by
  have hsome : (some b : Option (Fin r)) = some c := by
    rw [← hb, hc]
  exact Option.some.inj hsome

/-- 任意 d=1 模型自动互斥：一个状态不可能有两个不同成功分支。 -/
theorem dim_one_at_most_one {State Point : Type} {r : ℕ}
    (H : MultiBranchRetrieval State Point r 1)
    (s : State) {b c : Fin r}
    (hb : H.branchSuccessful s b) (hc : H.branchSuccessful s c) :
    b = c := by
  by_contra hne
  have h2 := two_distinct_branches_dim_ge_two H s hne hb hc
  omega

/-- 互斥情形 sharpness：每个状态至多一个成功分支时 d=1 足够。 -/
theorem mutually_exclusive_one_dimension (State : Type) (r : ℕ)
    (success : State → Option (Fin r)) :
    ∃ H : MultiBranchRetrieval State (Option (Fin r)) r 1,
      H = optionBranchModel State r success ∧
      ∀ s b c,
        H.branchSuccessful s b → H.branchSuccessful s c → b = c := by
  refine ⟨optionBranchModel State r success, rfl, ?_⟩
  intro s b c hb hc
  exact optionBranchModel_at_most_one success s hb hc

/-- 边界：不证明 P=NP、图灵机时间或物理实现。 -/
def MutualExclusionRetrievalImpliesPEqualsNP : Prop := False

theorem mutual_exclusion_retrieval_not_p_eq_np :
    ¬ MutualExclusionRetrievalImpliesPEqualsNP := by
  intro h
  exact h

end ProjectionPhysics.PESMutualExclusionRetrieval
