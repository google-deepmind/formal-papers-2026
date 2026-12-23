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
public import Papers.arxiv_2611_05981.TreeCycle

/-!
# Acyclicity from the exact count of exposed occurrences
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

/-- The recorded cardinality relation excludes every cycle by the
connected-graph edge bound. -/
theorem Closed.forest (h : Closed L z o H) :
    ForestAt (drawFormula (indexed L.form)) univ o H := by
  let F := drawFormula (indexed L.form)
  have hw (i) : (F i).vars.card = k := (mem_powersetCard.mp (indexed L.form i).1.property).2
  by_contra hc
  have hd := cyclic_ball_dense_in (F := F) (r := H) (I := univ) hw o hc
  have ht : (retained F (factorBall F univ H o).1).card ≤ L.form.card := by
    refine (card_le_univ _).trans_eq ?_
    rw [Fintype.card_fin, Multiset.length_toList]
  have hh := hd.trans (Nat.mul_le_mul_left _ ht)
  change (factorBall (drawFormula (indexed L.form)) univ H o).1.card ≤ _ at hh
  rw [h.ball h.own, h.size] at hh
  omega

/-- Acyclicity only uses the occurrences in the exposed ball. Outside
clauses may touch its boundary without changing this conclusion. -/
theorem Closed.forest_of_agrees (h : Closed L z o (r + 1)) (ha : Agrees L d I) :
    ForestAt (drawFormula d) I o (r + 1) := by
  let J := (factorBall (drawFormula d) I (r + 1) o).2
  have he : sampleAt d J = L.form := h.sample ha
  have ha' : Agrees L d J := by rw [Agrees, he, h.filter_form]
  have ht : LocallyTreeStructured (drawFormula (indexed L.form)) univ (r + 1)
      L.form.toList.length o :=
    ⟨h.forest, fun _ _ ↦ (card_le_univ _).trans_eq (Fintype.card_fin _)⟩
  have hh : LocallyTreeStructured (drawFormula d) J (r + 1) L.form.toList.length o :=
    Escape.tree_mask_congr ((Spread.bag_indexed L.form).trans he.symm) ht
  have hf := hh.1
  change (restrictedFactorGraph (drawFormula d) J
    (factorBall (drawFormula d) I (r + 1) o).1).leviGraph.IsAcyclic
  rw [h.ball ha]
  rw [h.all he, h.ball ha'] at hf
  exact hf

theorem Closed.valid (h : Closed L z o H) :
    Satisfies (drawFormula (indexed L.form)) univ z := by
  intro i hi
  exact card_pos.mp (h.active_clause ((indexed_mem _ _).mpr ⟨i, hi, rfl⟩)).1

theorem degree_indexed (R : Multiset (RandomClause n k)) (u : Fin n) :
    (incidentClauses (drawFormula (indexed R)) univ u).card = degree R u := by
  have ht := countP_bag (fun c ↦ u ∈ (drawClause c).vars) (indexed R)
  rw [Spread.bag_indexed] at ht
  exact ht.symm

end

end

end Papers.arxiv_2611_05981.Neighborhood
