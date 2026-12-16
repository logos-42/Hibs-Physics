-- ProjectionPhysics — PESMultiBranchScan：多分支聚合扫描与完整签名容量
--
-- 多分支检索接口有 r 个标签、d 个坐标，每个坐标读 Option (Fin r)。
-- 完整坐标签名 `Fin d → Option (Fin r)` 的容量是 (r+1)^d。
-- 但若把所有坐标聚合为“每个标签是否被某坐标支持”的支持向量：
--   multiRetrievalScan H s : Fin r → Bool，
-- 则容量只有 2^r，与坐标数 d 无关（只剩标签支持集合）。
--
-- 本模块证明：
--   1. multiRetrievalScan 第 b 位 = true ⇔ branchSuccessful s b；
--   2. 若聚合扫描在状态上单射，则 |State| ≤ 2^r；
--   3. 对 r=2，聚合扫描容量 4（对应之前双分支 Bool×Bool 扫描）。
--
-- 不证明 P=NP、图灵机时间或物理实现。

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

import ProjectionPhysics.Explorations.PESMultiBranchRetrieval

namespace ProjectionPhysics.PESMultiBranchScan

open ProjectionPhysics.PESMultiBranchRetrieval

/-- 聚合支持扫描：对每个标签 b，是否存在某个坐标读出 some b。 -/
noncomputable def multiRetrievalScan {State Point : Type} {r d : ℕ}
    (H : MultiBranchRetrieval State Point r d) (s : State) :
    Fin r → Bool := by
  classical
  exact fun b =>
    if ∃ i : Fin d, H.retrieve (H.pointAt s) i = some b then true else false

/-- 聚合扫描第 b 位为 true 精确等价于分支 b 可成功。 -/
theorem multiRetrievalScan_true_iff {State Point : Type} {r d : ℕ}
    (H : MultiBranchRetrieval State Point r d) (s : State) (b : Fin r) :
    multiRetrievalScan H s b = true ↔ H.branchSuccessful s b := by
  classical
  unfold multiRetrievalScan
  split_ifs with h
  · constructor
    · intro _
      rcases h with ⟨i, hi⟩
      exact H.retrieve_sound s i b hi
    · intro _
      rfl
  · constructor
    · intro hbot
      simp at hbot
    · intro hsucc
      rcases H.retrieve_complete s b hsucc with ⟨i, hi⟩
      exact False.elim (h ⟨i, hi⟩)

/-- 聚合扫描输出空间容量是 2^r。 -/
theorem multiRetrievalScan_capacity (r : ℕ) :
    Fintype.card (Fin r → Bool) = 2 ^ r := by
  simp

/-- 若聚合扫描在状态上单射，则状态数不超过 2^r。 -/
theorem multiScan_injective_card_le {State Point : Type} [Fintype State]
    {r d : ℕ} (H : MultiBranchRetrieval State Point r d)
    (hinj : Function.Injective (multiRetrievalScan H)) :
    Fintype.card State ≤ 2 ^ r := by
  have hcard := Fintype.card_le_of_injective (multiRetrievalScan H) hinj
  simpa [multiRetrievalScan_capacity r] using hcard

/-- 具体 r=2：聚合扫描最多 4 个输出。 -/
theorem double_branch_scan_capacity :
    Fintype.card (Fin 2 → Bool) = 4 := by
  simp

/-- 边界：不证明 P=NP、图灵机时间或物理实现。 -/
def MultiBranchScanImpliesPEqualsNP : Prop := False

theorem multi_branch_scan_not_p_eq_np :
    ¬ MultiBranchScanImpliesPEqualsNP := by
  intro h
  exact h

end ProjectionPhysics.PESMultiBranchScan
