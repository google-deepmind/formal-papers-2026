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

public import Papers.arxiv_2611_05981.NeighborhoodLabels
public import Papers.arxiv_2611_05981.EscapeActive

/-!
# A bijection for the active clauses incident to a vertex
-/

namespace Papers.arxiv_2611_05981.Neighborhood

public section

noncomputable section

open Real Finset SoftField TreeFlow Augmentation LocalRepair

variable {n k j : ℕ} {z : Assignment n} {v u : Fin n} {B V : Finset (Fin n)}
  {μ : ℝ}

theorem mask_inj (c : RowClause k z v) : Function.Injective (mask c) := by
  intro s t he
  apply Prod.ext
  · exact Bool.eq_iff_iff.mpr (by rw [← parent_mask c, he, parent_mask])
  · ext i
    rw [← child_mask c, he, child_mask]

theorem mask_surj (c : RowClause k z v) {U : Finset (Fin n)}
    (h : U ⊆ (drawClause c.val).vars) : ∃ s, mask c s = U := by
  let s : Shape (k - 1) := (decide (v ∈ U), univ.filter fun i ↦ child c i ∈ U)
  refine ⟨s, ?_⟩
  ext u
  by_cases hv : u = v
  · subst u
    simp [parent_mask, s]
  by_cases hu : u ∈ (drawClause c.val).vars
  · obtain ⟨i, rfl⟩ := child_surj (c := c) (mem_erase.mpr ⟨hv, hu⟩)
    simp [child_mask, s]
  exact iff_of_false (mt (fun h ↦ mask_subset c s h) hu) (mt (fun h' ↦ h h') hu)

theorem signAt_sat (z : Assignment n) (a : RandomClause n k) :
    signAt z a.1 (sat (drawClause a) z) = a := by
  rcases a with ⟨s, f⟩
  unfold signAt
  congr 1
  funext i
  simp only [mem_sat, drawClause, i.property, dite_true, true_and]
  cases z i <;> cases f i <;> simp

/-- One exposed scope and its active signs. -/
abbrev Item (k : ℕ) (z : Assignment n) (v : Fin n) :=
  RowClause k z v × ↥(active (k - 1))

/-- The signed clause obtained from the scope and pattern of a row item. -/
@[expose] def signed (a : Item k z v) := pack a.1 a.2.val

theorem signed_active (a : Item k z v) : Escape.active z (signed a) := by
  rw [Escape.active, signed, pack_sat, mask_card]
  exact (mem_filter.mp a.2.property).2

theorem signed_parent (a : Item k z v) : v ∈ (drawClause (signed a)).vars := row_parent a.1

theorem signed_inj : Function.Injective (signed (k := k) (z := z) (v := v)) := by
  rintro ⟨c, s⟩ ⟨d, t⟩ he
  have hc := congrArg (fun a ↦ (drawClause a).vars.erase v) he
  have he' : c = d := rowPartners_injective hc
  subst d
  have h : mask c s.val = mask c t.val :=
    (pack_sat c s.val).symm.trans ((congrArg (fun a ↦ sat (drawClause a) z) he).trans
      (pack_sat c t.val))
  exact Prod.ext rfl (Subtype.ext (mask_inj c h))

theorem signed_surj {a : RandomClause n k} (ha : Escape.active z a)
    (hv : v ∈ (drawClause a).vars) : ∃ i : Item k z v, signed i = a := by
  let c : RowClause k z v :=
    ⟨signAt z a.1 {v}, sat_signAt z (singleton_subset_iff.mpr hv)⟩
  obtain ⟨s, hs⟩ := mask_surj c (U := sat (drawClause a) z) (fun _ hu ↦ (mem_sat.mp hu).1)
  have hh : s ∈ active (k - 1) := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [← mask_card c, hs]
    exact ha
  refine ⟨⟨c, s, hh⟩, ?_⟩
  change signAt z a.1 (mask c s) = a
  rw [hs, signAt_sat]

/-- Inject the active patterns into unordered pairs with repetitions. -/
theorem patterns_bound (c : RowClause k z v) : (active (k - 1)).card ≤ k ^ 2 := by
  let U := (drawClause c.val).vars
  let T := (U ×ˢ U).image (fun p ↦ ({p.1, p.2} : Finset (Fin n)))
  have ht : (active (k - 1)).card ≤ T.card := by
    refine card_le_card_of_injOn (mask c) ?_ (mask_inj c).injOn
    intro s hs
    have h := (mem_filter.mp hs).2
    rw [← mask_card c] at h
    have hi : mask c s ⊆ U := mask_subset c s
    rcases (show (mask c s).card = 1 ∨ (mask c s).card = 2 by omega) with h1 | h2
    · obtain ⟨i, he⟩ := card_eq_one.mp h1
      have hm := hi (show i ∈ mask c s by simp [he])
      exact mem_image.mpr ⟨(i, i), mem_product.mpr ⟨hm, hm⟩, by simp [he]⟩
    · obtain ⟨i, j, _, he⟩ := card_eq_two.mp h2
      exact mem_image.mpr ⟨(i, j), mem_product.mpr
        ⟨hi (by simp [he]), hi (by simp [he])⟩, he.symm⟩
  exact (ht.trans card_image_le).trans_eq (by rw [card_product, sq,
    show U.card = k from (mem_powersetCard.mp c.val.1.property).2])

end

end

end Papers.arxiv_2611_05981.Neighborhood
