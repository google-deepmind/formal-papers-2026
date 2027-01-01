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

public import Papers.arxiv_2611_05981.WitnessMajorant
public import Papers.arxiv_2611_05981.WitnessConstraints

/-!
# Reading outside variables, zero rows and zero columns from a clause sequence
-/

namespace Papers.arxiv_2611_05981.Witness

public section

noncomputable section

open Finset Real SoftField

open AuxiliaryCore

variable {n k m j q r : ℕ} {U W S R V A L B : Finset (Fin n)} {v w : Fin n}
  {x y : Assignment n} {c : RandomClause n k} {d : FormulaDraw n k j}
  {ε κ N u ξ T ρ : ℝ}
  {τ : ℝ}

private theorem test_pos {p q : Prop} [Decidable p] [Decidable q] :
    0 < (if p then if q then 1 else 0 else 0 : ℕ) ↔ q ∧ p := by
  by_cases h : p <;> by_cases g : q <;> simp [h, g]

theorem record_outside (i : ↥(Wᶜ)) :
    0 < (record x W S L c).1 i ↔ externally x W c i := by
  simp only [record]
  rw [Finset.sum_apply, sum_pos_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)]
  simp only [ite_apply, tick, Pi.zero_apply, test_pos, mem_univ, true_and, exists_eq_left']

theorem record_row (v : ↥S) :
    0 < (record x W S L c).2.1 v ↔ ∃ w : ↥L, link x W S L c (v, w) := by
  rw [record, Prod.fst_sum, Finset.sum_apply, sum_pos_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)]
  simp only [apply_ite Prod.fst, ite_apply, endpoints, tick, Prod.fst_zero, Pi.zero_apply,
    test_pos, mem_univ, true_and, Prod.exists]
  rw [exists_comm]
  simp only [exists_eq_left']

theorem record_col (w : ↥L) :
    0 < (record x W S L c).2.2 w ↔ ∃ v : ↥S, link x W S L c (v, w) := by
  rw [record, Prod.snd_sum, Finset.sum_apply, sum_pos_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)]
  simp only [apply_ite Prod.snd, ite_apply, endpoints, tick, Prod.snd_zero, Pi.zero_apply,
    test_pos, mem_univ, true_and, Prod.exists]
  simp only [exists_eq_left']

theorem outside_pos (hu : unforced (drawFormula d) x ⊆ W) (i : ↥(Wᶜ)) :
    0 < (shift (record x W S L) ⟨j, d⟩).1 i := by
  have hn := mt (@hu i.val) (mem_compl.mp i.property)
  rw [mem_unforced, not_forall] at hn
  obtain ⟨a, hf⟩ := hn
  rw [shift, Prod.fst_sum, Finset.sum_apply, sum_pos_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)]
  exact ⟨a, mem_univ _, (record_outside i).mpr (not_not.mp hf)⟩

theorem outside_full (hu : unforced (drawFormula d) x ⊆ W) (S L : Finset (Fin n)) :
    penalty 0 (shift (record x W S L) ⟨j, d⟩).1 = 1 :=
  prod_eq_one fun i _ ↦ ite_eq_right (outside_pos hu i).ne'

theorem row_pos (hu : unforced (drawFormula d) x = U) (v : ↥S) :
    0 < (shift (record x (U ∪ S) S L) ⟨j, d⟩).2.1 v ↔
      ∃ w ∈ L, 0 < entry (drawFormula d) x S v.val w := by
  rw [shift, Prod.snd_sum, Prod.fst_sum, Finset.sum_apply,
    sum_pos_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)]
  simp only [mem_univ, true_and, record_row]
  rw [exists_comm]
  simp only [Subtype.exists, exists_prop, entry_pos, link, Edge, partners, hu, drawFormula]

theorem col_pos (hu : unforced (drawFormula d) x = U) (w : ↥L) :
    0 < (shift (record x (U ∪ S) S L) ⟨j, d⟩).2.2 w ↔
      ∃ v ∈ S, 0 < entry (drawFormula d) x S v w.val := by
  rw [shift, Prod.snd_sum, Prod.snd_sum, Finset.sum_apply,
    sum_pos_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)]
  simp only [mem_univ, true_and, record_col]
  rw [exists_comm]
  simp only [Subtype.exists, exists_prop, entry_pos, link, Edge, partners, hu, drawFormula]

theorem missing_card {f : ↥S → ℕ} {p : Fin n → Prop} [DecidablePred p]
    (hp : ∀ i : ↥S, f i = 0 ↔ p i.val) :
    #{i : ↥S | f i = 0} = #(S.filter p) := by
  refine card_bij (fun i _ ↦ i.val) (fun i hi ↦
    mem_filter.mpr ⟨i.property, (hp i).mp (mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  intro i hi
  obtain ⟨hs, ht⟩ := mem_filter.mp hi
  exact ⟨⟨i, hs⟩, mem_filter.mpr ⟨mem_univ _, (hp _).mpr ht⟩, rfl⟩

theorem read_charge (hu : unforced (drawFormula d) x = U) (S R : Finset (Fin n)) (ξ : ℝ) :
    charge ξ (shift (record x (U ∪ S) S (S ∪ R)) ⟨j, d⟩).2 =
      ξ ^ ((zeroRows (drawFormula d) x S R).card + (zeroCols (drawFormula d) x S R).card) := by
  rw [charge, penalty_eq, penalty_eq, ← pow_add, zeroRows, zeroCols]
  congr 1
  refine congrArg₂ Nat.add (missing_card ?_) (missing_card ?_)
  · intro v
    rw [← Nat.le_zero, ← Nat.not_lt, row_pos hu]
    simp
  · intro w
    rw [← Nat.le_zero, ← Nat.not_lt, col_pos hu]
    simp

end

end

end Papers.arxiv_2611_05981.Witness
