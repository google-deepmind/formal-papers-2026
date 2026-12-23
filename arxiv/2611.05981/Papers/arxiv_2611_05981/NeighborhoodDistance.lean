module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.NeighborhoodClosed
public import Papers.arxiv_2611_05981.PruneLayer

/-!
# Distances after every interior vertex has been inspected
-/

namespace Papers.arxiv_2611_05981.Neighborhood

public section

noncomputable section

open Real Finset SoftField TreeFlow Augmentation LocalRepair

open ConnectEvents Reveal

variable {n k j : ℕ} {z : Assignment n} {v u : Fin n} {B V : Finset (Fin n)}
  {μ : ℝ} {b : ℕ} {H r t : ℕ} {o w : Fin n}
  {L M N : Ledger n k} {c : RandomClause n k}
variable {m : ℕ} {d : FormulaDraw n k m} {I : Finset (Fin m)}
  {R : Multiset (RandomClause n k)}

theorem Well.reachable (h : Well L z o H) (ha : Agrees L d I)
    (hv : v ∈ L.seen) (hr : L.level v ≤ r) : v ∈ near (drawFormula d) I o r := by
  induction r generalizing v with
  | zero =>
    by_cases he : v = o
    · exact he.symm ▸ root_mem_ball _ _ _
    obtain ⟨w, hw, c, hc, hv⟩ := h.reached _ hv he
    have ht := (h.step w hw c hc v hv).2
    omega
  | succ r ih =>
    by_cases he : v = o
    · exact he.symm ▸ root_mem_ball _ _ _
    obtain ⟨w, hw, c, hc, hv⟩ := h.reached _ hv he
    have ht := (h.step w hw c hc v hv).2
    obtain ⟨i, hi, rfl⟩ := ha.exists_index (mem_form.mpr ⟨w, hw, hc⟩)
    exact near_step (ih (h.sub hw) (by omega)) hi (h.marks _ hw _ hc).2 (mem_erase.mp hv).2

theorem Closed.near_iff (h : Closed L z o H) (ha : Agrees L d I) (hr : r ≤ H) :
    v ∈ near (drawFormula d) I o r ↔ v ∈ L.seen ∧ L.level v ≤ r := by
  refine ⟨?_, fun hv ↦ h.reachable ha hv.1 hv.2⟩
  induction r generalizing v with
  | zero =>
    intro hv
    rw [near, variableBall, mem_singleton] at hv
    subst v
    exact ⟨h.root, h.zero.le⟩
  | succ r ih =>
    intro hv
    by_cases he : v = o
    · subst v
      exact ⟨h.root, h.zero.trans_le (Nat.zero_le _)⟩
    obtain ⟨u, hu, i, hi, hui, hvi⟩ := near_last hv he
    obtain ⟨hus, hud⟩ := ih (by omega) hu
    have hc := ha.contains hi (h.done_iff.mpr ⟨hus, by omega⟩) hui
    refine ⟨h.scope hc hvi, ?_⟩
    obtain ⟨w, hw, hiw⟩ := mem_form.mp hc
    exact (h.level_range hw hiw hvi).2.trans
      (Nat.add_le_add_right ((h.level_range hw hiw hui).1.trans hud) 1)

theorem Closed.ball (h : Closed L z o H) (ha : Agrees L d I) :
    (factorBall (drawFormula d) I H o).1 = L.seen := by
  ext v
  exact (h.near_iff ha le_rfl).trans (and_iff_left_of_imp (h.depth v))

theorem Closed.inner (h : Closed L z o (r + 1)) (ha : Agrees L d I) :
    LocalRepair.inner d I r o = L.done := by
  ext v
  rw [h.done_iff, Nat.lt_succ_iff]
  exact h.near_iff ha (Nat.le_succ r)

theorem Closed.sample (h : Closed L z o (r + 1)) (ha : Agrees L d I) :
    sampleAt d (factorBall (drawFormula d) I (r + 1) o).2 = L.form := by
  rw [outer_eq, h.inner ha, sampleAt_filter]
  exact ha

theorem Closed.all (h : Closed L z o (r + 1)) (he : sampleAt d I = L.form) :
    (factorBall (drawFormula d) I (r + 1) o).2 = I := by
  have ha : Agrees L d I := by rw [Agrees, he, h.filter_form]
  rw [outer_eq, h.inner ha]
  refine filter_true_of_mem ?_
  intro j hj
  have hc : d j ∈ L.form := he ▸ Multiset.mem_sum.mpr
    ⟨j, hj, Multiset.mem_singleton_self _⟩
  obtain ⟨u, hu, hju⟩ := mem_form.mp hc
  exact ⟨u, hu, (h.marks _ hu _ hju).2⟩

end

end

end Papers.arxiv_2611_05981.Neighborhood
