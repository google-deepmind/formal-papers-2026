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

public import Papers.arxiv_2611_05981.NeighborhoodDistance

/-!
# The rows of an exploration are exactly the algorithm's child clauses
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

/-- Condition for an occurrence to be an outgoing branch at v,
where U is the variable ball through the level of v. -/
@[expose] def outgoing (U : Finset (Fin n)) (v : Fin n) (c : RandomClause n k) :=
  v ∈ (drawClause c).vars ∧ Disjoint ((drawClause c).vars.erase v) U

instance (U : Finset (Fin n)) (v : Fin n) (c : RandomClause n k) :
    Decidable (outgoing U v c) := by unfold outgoing; infer_instance

theorem branches_filter (d : FormulaDraw n k m) (I : Finset (Fin m))
    (o : Fin n) (r : ℕ) (v : Fin n) :
    sampleAt d (branches (drawFormula d) I o r v) =
      (sampleAt d I).filter (outgoing (near (drawFormula d) I o r) v) := by
  rw [← sampleAt_filter]
  apply congrArg (sampleAt d)
  ext j
  rw [branches, incidentClauses, Finset.mem_filter, Finset.mem_filter,
    Finset.mem_filter, and_assoc]
  rfl

theorem Closed.outgoing_iff (h : Closed L z o H) (ha : Agrees L d I)
    (hv : v ∈ L.done) (hw : w ∈ L.done) (hc : c ∈ L.row w) :
    outgoing (near (drawFormula d) I o (L.level v)) v c ↔ w = v := by
  have ht := h.depth _ (h.sub hv)
  constructor
  · rintro ⟨hi, hd⟩
    by_contra he
    have hh := h.reachable ha (h.sub hw) (h.level_range hw hc hi).1
    exact disjoint_left.mp hd (mem_erase.mpr ⟨he, (h.marks _ hw _ hc).2⟩) hh
  · rintro rfl
    refine ⟨(h.marks _ hw _ hc).2, disjoint_left.mpr fun u hu hh ↦ ?_⟩
    have he := (h.step _ hw _ hc _ hu).2
    have hl := ((h.near_iff ha ht).mp hh).2
    omega

theorem Closed.branches (h : Closed L z o H) (he : sampleAt d I = L.form)
    (hv : v ∈ L.done) :
    sampleAt d (Reveal.branches (drawFormula d) I o (L.level v) v) = L.row v := by
  have ha : Agrees L d I := by rw [Agrees, he, h.filter_form]
  let P := outgoing (k := k) (near (drawFormula d) I o (L.level v)) v
  let F : Multiset (RandomClause n k) →+ Multiset (RandomClause n k) :=
    ⟨⟨Multiset.filter P, rfl⟩, Multiset.filter_add P⟩
  rw [branches_filter, he]
  change F (∑ w ∈ L.done, L.row w) = _
  rw [map_sum, sum_eq_single_of_mem v hv]
  · exact Multiset.filter_eq_self.mpr (fun _ hc ↦ (h.outgoing_iff ha hv hv hc).mpr rfl)
  · intro w hw hn
    exact Multiset.filter_eq_nil.mpr (fun _ hc ↦ mt (h.outgoing_iff ha hv hw hc).mp hn)

end

end

end Papers.arxiv_2611_05981.Neighborhood
