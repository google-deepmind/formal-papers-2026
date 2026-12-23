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

public import Papers.arxiv_2611_05981.NeighborhoodLedger
public import Papers.arxiv_2611_05981.RepairAvoidScore

/-!
# Completed explorations and the occurrences in a finite formula
-/

namespace Papers.arxiv_2611_05981.Neighborhood

public section

noncomputable section

open Real Finset SoftField TreeFlow Augmentation LocalRepair

open ConnectEvents

variable {n k j : ℕ} {z : Assignment n} {v u : Fin n} {B V : Finset (Fin n)}
  {μ : ℝ} {b : ℕ} {H r t : ℕ} {o w : Fin n}
  {L M N : Ledger n k} {c : RandomClause n k}
variable {m : ℕ} {d : FormulaDraw n k m} {I : Finset (Fin m)}
  {R : Multiset (RandomClause n k)}

/-- Every variable strictly inside the radius has been examined. -/
structure Closed (L : Ledger n k) (z : Assignment n) (o : Fin n) (H : ℕ) : Prop
    extends Well L z o H where
  stop : L.pending H = ∅

/-- The draw agrees with the exploration on all occurrences at inspected vertices. -/
@[expose] def Agrees (L : Ledger n k) (d : FormulaDraw n k m) (I : Finset (Fin m)) :=
  (sampleAt d I).filter (touches L.done) = L.form

theorem Closed.done_iff (h : Closed L z o H) :
    v ∈ L.done ↔ v ∈ L.seen ∧ L.level v < H := by
  refine ⟨h.inside _, fun hv ↦ ?_⟩
  by_contra hd
  have hp := mem_pending.mpr ⟨hv.1, hv.2, hd⟩
  rw [h.stop] at hp
  exact notMem_empty _ hp

theorem Well.filter_form (h : Well L z o H) : L.form.filter (touches L.done) = L.form := by
  refine Multiset.filter_eq_self.mpr fun c hc ↦ ?_
  obtain ⟨v, hv, hh⟩ := mem_form.mp hc
  exact ⟨v, hv, (h.marks _ hv _ hh).2⟩

theorem Well.own (h : Well L z o H) : Agrees L (indexed L.form) univ := by
  unfold Agrees
  rw [show sampleAt (indexed L.form) univ = L.form from Spread.bag_indexed _, h.filter_form]

theorem Well.extra (h : Well L z o H)
    (hr : ∀ c ∈ R, Disjoint (drawClause c).vars L.done) :
    Agrees L (indexed (L.form + R)) univ := by
  have hh : R.filter (touches L.done) = 0 := by
    refine Multiset.filter_eq_nil.mpr ?_
    rintro c hc ⟨u, hu, ht⟩
    exact disjoint_left.mp (hr c hc) ht hu
  unfold Agrees
  rw [show sampleAt (indexed (L.form + R)) univ = L.form + R from Spread.bag_indexed _,
    Multiset.filter_add, hh, add_zero, h.filter_form]

theorem Agrees.exists_index (h : Agrees L d I) (hc : c ∈ L.form) : ∃ i ∈ I, d i = c := by
  rw [← h] at hc
  obtain ⟨i, hi, he⟩ := Multiset.mem_sum.mp (Multiset.mem_filter.mp hc).1
  exact ⟨i, hi, (Multiset.mem_singleton.mp he).symm⟩

theorem Agrees.contains (h : Agrees L d I) {i : Fin m} (hi : i ∈ I)
    (hv : v ∈ L.done) (hv' : v ∈ (drawFormula d i).vars) : d i ∈ L.form := by
  rw [← h]
  exact Multiset.mem_filter.mpr
    ⟨Multiset.mem_sum.mpr ⟨i, hi, Multiset.mem_singleton_self _⟩, v, hv, hv'⟩

theorem Well.level_range (h : Well L z o H) (hv : v ∈ L.done) (hc : c ∈ L.row v)
    (hu : u ∈ (drawClause c).vars) :
    L.level v ≤ L.level u ∧ L.level u ≤ L.level v + 1 := by
  by_cases he : u = v
  · simp [he]
  rw [(h.step _ hv _ hc _ (mem_erase.mpr ⟨he, hu⟩)).2]
  simp

end

end

end Papers.arxiv_2611_05981.Neighborhood
