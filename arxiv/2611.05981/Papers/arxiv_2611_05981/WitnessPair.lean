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

public import Papers.arxiv_2611_05981.WitnessCell

/-!
# Intensities of directed matrix entries and the two-true-literal pool
-/

namespace Papers.arxiv_2611_05981.Witness

public section

noncomputable section

open Finset Real SoftField

open AuxiliaryCore

variable {n k m j q r : ℕ} {U W S R V A L B : Finset (Fin n)} {v w : Fin n}
  {x y : Assignment n} {c : RandomClause n k} {d : FormulaDraw n k j}
  {ε κ N u ξ T ρ : ℝ}

/-- A clause forcing v and meeting the enlarged set W only at v and w. -/
@[expose] def Edge (x : Assignment n) (W : Finset (Fin n)) (v w : Fin n)
    (c : RandomClause n k) :=
  Forces (drawClause c) x v ∧ ((drawClause c).vars ∩ W).erase v = {w}

instance (x : Assignment n) (W : Finset (Fin n)) (v w : Fin n)
    (c : RandomClause n k) : Decidable (Edge x W v w c) := by
  unfold Edge
  infer_instance

theorem force_in (hc : Forces (drawClause c) x v) : v ∈ (drawClause c).vars :=
  (mem_sat.mp (show v ∈ sat (drawClause c) x by rw [hc]; exact mem_singleton_self _)).1

theorem edge_eq (hv : v ∈ W) (hne : v ≠ w) :
    Edge x W v w c ↔ c ∈ cell k x W {v, w} {v} := by
  rw [Edge, cell, mem_filter, and_iff_right (mem_univ _)]
  refine and_congr_right fun hf ↦ ?_
  have hh := mem_inter.mpr ⟨force_in hf, hv⟩
  exact ⟨fun h ↦ (insert_erase hh).symm.trans (congrArg (insert v) h),
    fun h ↦ by rw [h, erase_insert (by simpa using hne)]⟩

theorem edge_sum (x : Assignment n) (m : ℕ) (hk : 2 ≤ k) (hv : v ∈ W) (hw : w ∈ W) :
    ∑ c : RandomClause n k with Edge x W v w c, intensity m x c ≤ entryRate k m W := by
  by_cases he : v = w
  · subst w
    have hn (c : RandomClause n k) : ¬Edge x W v v c := fun h ↦
      notMem_erase v _ (h.2.symm ▸ mem_singleton_self v)
    simp only [hn, filter_false, sum_empty, entryRate]
    exact mul_nonneg (Nat.cast_nonneg _) (unit_nonneg ..)
  have hs : {v, w} ⊆ W := insert_subset hv (singleton_subset_iff.mpr hw)
  have hc : ({v, w} : Finset (Fin n)).card = 2 := by simp [he]
  simp only [edge_eq hv he, filter_mem_eq_inter, univ_inter]
  exact (cell_sum x m hk hs (by simp) hc (singleton_nonempty v)).le

/-- Two true variables, both retained, and no other variable in W. -/
@[expose] def Twin (x : Assignment n) (W L : Finset (Fin n)) (c : RandomClause n k) :=
  (sat (drawClause c) x).card = 2 ∧ sat (drawClause c) x ⊆ L ∧
    (drawClause c).vars ∩ W = sat (drawClause c) x

instance (x : Assignment n) (W L : Finset (Fin n)) (c : RandomClause n k) :
    Decidable (Twin x W L c) := by
  unfold Twin
  infer_instance

theorem twin_sum (x : Assignment n) (m : ℕ) (hk : 2 ≤ k) (hs : L ⊆ W) :
    ∑ c : RandomClause n k with Twin x W L c, intensity m x c =
      (L.card.choose 2 : ℝ) * entryRate k m W := by
  let f (c : RandomClause n k) := sat (drawClause c) x
  have ht : ∀ c : RandomClause n k, Twin x W L c → f c ∈ powersetCard 2 L :=
    fun _ h ↦ mem_powersetCard.mpr ⟨h.2.1, h.1⟩
  rw [← sum_fiberwise_of_maps_to (t := powersetCard 2 L) (g := f)
    (fun c hc ↦ ht c (mem_filter.mp hc).2),
    ← card_powersetCard, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun T hT ↦ ?_
  obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hT
  rw [← cell_sum x m hk (hsub.trans hs) (Subset.refl T) hc (card_pos.mp (by omega))]
  apply sum_congr _ fun _ _ ↦ rfl
  ext c
  simp only [cell, mem_filter, mem_univ, true_and, Twin, f]
  exact ⟨fun h ↦ ⟨h.2, h.1.2.2.trans h.2⟩,
    fun h ↦ ⟨by rw [h.1]; exact ⟨hc, hsub, h.2⟩, h.1⟩⟩

end

end

end Papers.arxiv_2611_05981.Witness
