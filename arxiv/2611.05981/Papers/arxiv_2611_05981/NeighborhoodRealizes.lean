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

public import Papers.arxiv_2611_05981.NeighborhoodBranches
public import Papers.arxiv_2611_05981.NeighborhoodSeal
public import Papers.arxiv_2611_05981.TreeCountBits

/-!
# Interpreting the exposed trees in the reveal algorithm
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

/-- Equality of multisets gives an enumeration of the selected occurrences,
including distinct indices for any repeated clauses. -/
theorem enumerate {a : FormulaDraw n k j} (h : sampleAt d I = bag a) :
    ∃ e : Fin j ≃ ↥I, ∀ i, d (e i) = a i := by
  let q : FormulaDraw n k I.card := fun i ↦ d (I.equivFin.symm i)
  have he : bag q = sampleAt d I :=
    (I.equivFin.symm.sum_comp (fun i ↦ ({d i.val} : Multiset (RandomClause n k)))).trans
      (I.sum_subtype (p := fun i ↦ i ∈ I) (fun _ ↦ Iff.rfl)
        (fun i ↦ ({d i} : Multiset (RandomClause n k)))).symm
  obtain ⟨f, hf⟩ := Spread.embedding_of_bag_le (he.trans h).ge
  obtain ⟨g, _⟩ := Spread.embedding_of_bag_le (he.trans h).le
  have hb := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨f.injective, le_antisymm (Fintype.card_le_of_embedding f) (Fintype.card_le_of_embedding g)⟩
  exact ⟨(Equiv.ofBijective f hb).trans I.equivFin.symm, fun i ↦ (hf i).symm⟩

/-- Each recorded outgoing row, at its recorded depth, is precisely
the collection of branches used by the bottom-up update. -/
theorem Seal.realizes {x : Sample k t} (hs : Seal L z t v x) (h : Closed L z o H)
    (he : sampleAt d I = L.form) :
    Realizes (active (k - 1)) (drawFormula d) I o z t (L.level v) v x := by
  induction t generalizing v with
  | zero => trivial
  | succ t ih =>
    rw [Seal] at hs
    obtain ⟨hv, a, ha, hx⟩ := hs
    obtain ⟨e, hidx⟩ := enumerate ((h.branches he hv).trans ha)
    rw [Realizes]
    refine ⟨e, fun i ↦ ?_⟩
    have heq := congrArg drawClause (hidx i)
    change drawFormula d (e i) = drawClause (pack (a i) (x.2 i).2.val) at heq
    rw [heq]
    refine ⟨labels (a i), pack_shape _ _, fun p ↦ ?_⟩
    have hc : pack (a i) (x.2 i).2.val ∈ L.row v := by
      rw [ha]
      exact Multiset.mem_sum.mpr ⟨i, mem_univ _, Multiset.mem_singleton_self _⟩
    have ht := (h.step v hv _ hc (child (a i) p) (child_mem _ _)).2
    have hi := ih (hx i p)
    rw [ht] at hi
    exact hi

end

end

end Papers.arxiv_2611_05981.Neighborhood
