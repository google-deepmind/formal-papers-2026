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

public import Papers.arxiv_2611_05981.SupportCombine
public import Papers.arxiv_2611_05981.RowLabels
public import Papers.arxiv_2611_05981.RowSplitMark

/-!
# Identifying independent parent rows with the one-true part of a signed formula
-/

namespace Papers.arxiv_2611_05981.PoissonSupport

public section

noncomputable section

open Real Finset MeasureTheory ProbabilityTheory SoftField
open scoped NNReal ENNReal

open LocalRepair Augmentation

variable {n d : ℕ} {v : Fin n} {a : ℝ≥0} {h : d + 1 ≤ n}

/-- Encode the forced clause as a signed draw, discarding signs outside its scope. -/
@[expose] def signed (z : Assignment n) (i : Label n d) : RandomClause n (d + 1) :=
  let s : Scope n (d + 1) := ⟨(clause z i.1 i.2).vars,
    mem_powersetCard.mpr ⟨subset_univ _, clause_width ..⟩⟩
  ⟨s, fun u ↦ (clause z i.1 i.2).sign u⟩

theorem signed_vars (z : Assignment n) (i : Label n d) :
    (drawClause (signed z i)).vars = insert i.1 i.2.val := rfl

theorem signed_forces (z : Assignment n) (i : Label n d) :
    Forces (drawClause (signed z i)) z i.1 := by
  refine Eq.trans ?_ (clause_forces z i.1 i.2)
  ext u
  rw [mem_sat, mem_sat]
  refine and_congr_right fun hu ↦ ?_
  change u ∈ (signed z i).1.val at hu
  simp only [drawClause]
  rw [dite_eq_left hu]
  rfl

theorem prior (z : Assignment n) (v : Fin n) (s : Partners d v) :
    rowPartners (⟨signed z ⟨v, s⟩, signed_forces z _⟩ : RowClause (d + 1) z v) = s.val := by
  have hv : v ∉ s.val := fun hv ↦
    (mem_erase.mp ((mem_powersetCard.mp s.property).1 hv)).1 rfl
  exact erase_insert hv

theorem signed_injective (z : Assignment n) :
    Function.Injective (signed (d := d) z) := by
  rintro ⟨v, s⟩ ⟨w, t⟩ he
  have hv : v = w := by
    have h := signed_forces z (d := d) ⟨v, s⟩
    rw [he] at h
    exact singleton_inj.mp (h.symm.trans (signed_forces z _))
  subst w
  have hs : s.val = t.val := by
    rw [← prior z v s, ← prior z v t]
    change (drawClause (signed z ⟨v, s⟩)).vars.erase v =
      (drawClause (signed z ⟨v, t⟩)).vars.erase v
    rw [he]
  rw [Subtype.ext hs]

theorem signed_onto (z : Assignment n) (c : RandomClause n (d + 1))
    (hc : (sat (drawClause c) z).card = 1) :
    ∃ i : Label n d, signed z i = c := by
  obtain ⟨v, hv⟩ := card_eq_one.mp hc
  let y : RowClause (d + 1) z v := ⟨c, hv⟩
  let s : Partners d v := ⟨rowPartners y, rowPartners_mem y⟩
  have he : (⟨signed z ⟨v, s⟩, signed_forces z _⟩ : RowClause (d + 1) z v) = y :=
    rowPartners_injective (prior z v s)
  exact ⟨⟨v, s⟩, congrArg Subtype.val he⟩

theorem signed_sum (z : Assignment n) (f : RandomClause n (d + 1) → ℝ) :
    ∑ i : Label n d, f (signed z i) =
      ∑ c : RandomClause n (d + 1) with (sat (drawClause c) z).card = 1, f c := by
  refine sum_bij (fun i _ ↦ signed z i) ?_
    (fun _ _ _ _ he ↦ signed_injective z he) ?_ (fun _ _ ↦ rfl)
  · intro i _
    exact mem_filter.mpr ⟨mem_univ _, by rw [show sat _ _ = _ from signed_forces z i,
      card_singleton]⟩
  · intro c hc
    obtain ⟨i, rfl⟩ := signed_onto z c (mem_filter.mp hc).2
    exact ⟨i, mem_univ _, rfl⟩

end

end

end Papers.arxiv_2611_05981.PoissonSupport
