-- ProjectionPhysics — PESRetrievalObservability：一次扫描输出与完整检索签名的区别
--
-- 上一轮得到完整检索签名 Fin d → Option Bool 的容量 3^d。
-- 本轮精分：
--   1. 一次 retrievalScan 只输出 Bool × Bool（最多 4 种结果）；
--   2. 若两状态扫描结果相同，则它们对 true/false 分支的可成功性完全一致；
--   3. 若要求 retrievalScan 在所有状态上单射，则状态数 ≤ 4；
--   4. 具体：3-bit 搜索空间有 8 个状态，scan 不可能单射。
--
-- 结论：scan 是分支支持判定器，不是完整状态编码器；要完整区分状态，
-- 必须保留/读取完整 Fin d 坐标签名，并额外满足签名可观测完备性。
--
-- 不证明 P=NP、图灵机时间或物理实现。

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

import ProjectionPhysics.Explorations.PESRetrievalDimension
import ProjectionPhysics.Explorations.PESRetrievalCapacity

namespace ProjectionPhysics.PESRetrievalObservability

open ProjectionPhysics
open ProjectionPhysics.HolographicSearchDimension
open ProjectionPhysics.PESRetrievalDimension
open ProjectionPhysics.PESRetrievalCapacity

/-- 两个状态若扫描结果相同，则对每个分支的可成功性相同。 -/
theorem retrievalScan_eq_imp_branchSuccessful_iff {State Point : Type} {d : ℕ}
    (H : HolographicRetrievalDimension State Point d) {s t : State}
    (h : retrievalScan H s = retrievalScan H t) (b : Bool) :
    H.branchSuccessful s b ↔ H.branchSuccessful t b := by
  have hs : retrievalSupports H s b = true ↔ H.branchSuccessful s b :=
    retrievalSupports_iff_branchSuccessful H s b
  have ht : retrievalSupports H t b = true ↔ H.branchSuccessful t b :=
    retrievalSupports_iff_branchSuccessful H t b
  have hb : retrievalSupports H s b = retrievalSupports H t b := by
    cases b <;> simp [retrievalSupports, h]
  constructor
  · intro h1
    have htrue : retrievalSupports H s b = true := hs.mpr h1
    rw [hb] at htrue
    exact ht.mp htrue
  · intro h2
    have htrue : retrievalSupports H t b = true := ht.mpr h2
    rw [← hb] at htrue
    exact hs.mp htrue

/-- 一次扫描只有 Bool×Bool 输出；若它在状态上单射，状态数至多 4。 -/
theorem scan_injective_states_le_four {State Point : Type} [Fintype State] {d : ℕ}
    (H : HolographicRetrievalDimension State Point d)
    (hinj : Function.Injective (retrievalScan H)) :
    Fintype.card State ≤ 4 := by
  have hcard := Fintype.card_le_of_injective (retrievalScan H) hinj
  simpa using hcard

/-- 具体：3-bit 搜索空间有 8 个状态，一次 scan 不可能单射。 -/
theorem no_scan_injective_for_searchSpace_three {Point : Type} {d : ℕ}
    (H : HolographicRetrievalDimension (SearchSpace 3) Point d) :
    ¬ Function.Injective (retrievalScan H) := by
  intro hinj
  have hcard := scan_injective_states_le_four H hinj
  have h8 : (8 : ℕ) ≤ 4 := by
    simpa [searchSpace_card 3] using hcard
  omega

/-- 完整签名容量与扫描输出容量对照：签名有 3^d，扫描只有 4。 -/
theorem scan_output_card :
    Fintype.card (Bool × Bool) = 4 := by
  simp

/-- 边界：扫描与签名都只是数学接口，不证明复杂度或物理实现。 -/
def RetrievalScanImpliesPEqualsNP : Prop := False

theorem retrieval_scan_not_p_eq_np :
    ¬ RetrievalScanImpliesPEqualsNP := by
  intro h
  exact h

end ProjectionPhysics.PESRetrievalObservability
