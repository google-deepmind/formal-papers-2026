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

public import Papers.arxiv_2611_05981.TreeCountSigns
public import Papers.arxiv_2611_05981.RowLabelsBound

/-!
# All active sign patterns on a labelled clause
-/

namespace Papers.arxiv_2611_05981.Neighborhood

public section

noncomputable section

open Real Finset SoftField TreeFlow Augmentation LocalRepair

variable {n k j : ℕ} {z : Assignment n} {v u : Fin n} {B V : Finset (Fin n)}
  {μ : ℝ}

/-- Order the k-1 partners by any fixed enumeration, before choosing signs. -/
@[expose] def labels (c : RowClause k z v) :
    Reveal.Labels (drawClause c.val) v (k - 1) :=
  (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (rowPartners_card c))).symm

/-- Label at the given position among the partners of the parent. -/
@[expose] def child (c : RowClause k z v) (i : Fin (k - 1)) : Fin n := (labels c i).val

theorem child_mem (c : RowClause k z v) (i) : child c i ∈ rowPartners c :=
  (labels c i).property

theorem child_ne (c : RowClause k z v) (i) : child c i ≠ v :=
  (mem_erase.mp (child_mem c i)).1

theorem child_inj (c : RowClause k z v) : Function.Injective (child c) :=
  fun _ _ he ↦ (labels c).injective (Subtype.ext he)

theorem child_surj {c : RowClause k z v} (h : u ∈ rowPartners c) : ∃ i, child c i = u := by
  obtain ⟨i, he⟩ := (labels c).surjective ⟨u, h⟩
  exact ⟨i, congrArg Subtype.val he⟩

/-- Set of variables with a true literal in the new signing. -/
@[expose] def mask (c : RowClause k z v) (s : Shape (k - 1)) :=
  if s.1 then insert v (s.2.image (child c)) else s.2.image (child c)

theorem parent_mask (c : RowClause k z v) (s : Shape (k - 1)) :
    v ∈ mask c s ↔ s.1 = true := by
  have h : v ∉ s.2.image (child c) := by
    simp only [mem_image, not_exists, not_and]
    exact fun i _ ↦ child_ne c i
  simp [mask, h, apply_ite (v ∈ ·)]

theorem child_mask (c : RowClause k z v) (s : Shape (k - 1)) (i) :
    child c i ∈ mask c s ↔ i ∈ s.2 := by
  unfold mask
  split <;> simp [child_ne, (child_inj c).eq_iff]

theorem mask_card (c : RowClause k z v) (s : Shape (k - 1)) :
    (mask c s).card = truths s := by
  have h : v ∉ s.2.image (child c) := by
    simp only [mem_image, not_exists, not_and]
    exact fun i _ ↦ child_ne c i
  unfold mask truths
  split <;> simp [h, card_image_of_injective _ (child_inj c), Nat.add_comm]

theorem mask_subset (c : RowClause k z v) (s : Shape (k - 1)) :
    mask c s ⊆ (drawClause c.val).vars := by
  have h : s.2.image (child c) ⊆ (drawClause c.val).vars := by
    intro u hu
    obtain ⟨i, _, rfl⟩ := mem_image.mp hu
    exact (mem_erase.mp (child_mem c i)).2
  unfold mask
  split
  · exact insert_subset_iff.mpr ⟨row_parent c, h⟩
  · exact h

/-- Re-sign a fixed scope so that exactly the variables in the given set
have true literals. -/
@[expose] def signAt (z : Assignment n) (a : Scope n k) (U : Finset (Fin n)) :
    RandomClause n k := ⟨a, fun u ↦ if u.val ∈ U then z u else !z u⟩

theorem sat_signAt (z : Assignment n) {a : Scope n k} {U : Finset (Fin n)}
    (h : U ⊆ a.val) : sat (drawClause (signAt z a U)) z = U := by
  ext u
  by_cases hu : u ∈ U
  · simp [drawClause, signAt, hu, h hu]
  by_cases ha : u ∈ a.val <;> simp [drawClause, signAt, hu, ha]

/-- An occurrence with the given parent and ordered child satisfaction bits. -/
@[expose] def pack (c : RowClause k z v) (s : Shape (k - 1)) :=
  signAt z c.val.1 (mask c s)

theorem pack_sat (c : RowClause k z v) (s : Shape (k - 1)) :
    sat (drawClause (pack c s)) z = mask c s := sat_signAt z (mask_subset c s)

theorem pack_shape (c : RowClause k z v) (s : Shape (k - 1)) :
    Reveal.shape (drawClause (pack c s)) z v (labels c) = s := by
  apply Prod.ext
  · have h := parent_mask c s
    rw [← pack_sat, mem_sat, and_iff_right (show v ∈ (drawClause (pack c s)).vars from
      row_parent c)] at h
    simp [Reveal.shape, h]
  · ext i
    have h := child_mask c s i
    rw [← pack_sat, mem_sat, and_iff_right (show child c i ∈ (drawClause (pack c s)).vars from
      (mem_erase.mp (child_mem c i)).2)] at h
    exact (mem_filter.trans (and_iff_right (mem_univ i))).trans h

end

end

end Papers.arxiv_2611_05981.Neighborhood
