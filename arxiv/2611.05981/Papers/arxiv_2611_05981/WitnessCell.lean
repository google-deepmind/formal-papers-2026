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

public import Papers.arxiv_2611_05981.WitnessRates

/-!
# Counting signed clauses with prescribed intersection and true literals
-/

namespace Papers.arxiv_2611_05981.Witness

public section

noncomputable section

open Finset Real SoftField

open AuxiliaryCore

variable {n k m j q r : ℕ} {U W S R V A L B : Finset (Fin n)} {v w : Fin n}
  {x y : Assignment n} {c : RandomClause n k} {d : FormulaDraw n k j}
  {ε κ N u ξ T ρ : ℝ}

/-- The cell with intersection A and exactly the true literals in B. -/
@[expose] def cell (k : ℕ) (x : Assignment n) (W A B : Finset (Fin n)) :=
  univ.filter fun c : RandomClause n k ↦
    sat (drawClause c) x = B ∧ (drawClause c).vars ∩ W = A

theorem cell_card (x : Assignment n) (hk : 2 ≤ k) (ha : A ⊆ W) (hb : B ⊆ A)
    (ht : A.card = 2) :
    (cell k x W A B).card = (n - W.card).choose (k - 2) := by
  have he : (powersetCard (k - 2) Wᶜ).card = (n - W.card).choose (k - 2) := by
    rw [card_powersetCard, card_compl, Fintype.card_fin]
  rw [← he]
  refine card_bij (fun c _ ↦ (drawClause c).vars \ W) ?_ ?_ ?_
  · intro c hc
    have hf := (mem_filter.mp hc).2
    refine mem_powersetCard.mpr ⟨fun _ h ↦ mem_compl.mpr (mem_sdiff.mp h).2, ?_⟩
    have h' := card_sdiff_add_card_inter (drawClause c).vars W
    have hv : (drawClause c).vars.card = k := (mem_powersetCard.mp c.1.property).2
    rw [hf.2, ht, hv] at h'
    omega
  · intro c hc d hd eq
    obtain ⟨h₁, h₂⟩ := (mem_filter.mp hc).2
    obtain ⟨h₃, h₄⟩ := (mem_filter.mp hd).2
    have hu : c.1 = d.1 := by
      apply Subtype.ext
      change (drawClause c).vars = (drawClause d).vars
      rw [← sdiff_union_inter (drawClause c).vars W, eq, h₂, ← h₄, sdiff_union_inter]
    exact (Neighborhood.signAt_sat x c).symm.trans (by
      rw [hu, h₁, ← h₃, Neighborhood.signAt_sat])
  · intro T hT
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hT
    have hd : Disjoint T W :=
      disjoint_left.mpr fun _ hi hu ↦ mem_compl.mp (hs hi) hu
    have hv : (T ∪ A).card = k := by
      rw [card_union_of_disjoint (hd.mono_right ha), hc, ht, Nat.sub_add_cancel hk]
    let s : Scope n k := ⟨T ∪ A, mem_powersetCard.mpr ⟨subset_univ _, hv⟩⟩
    have hi : B ⊆ s.val := hb.trans subset_union_right
    refine ⟨Neighborhood.signAt x s B,
      mem_filter.mpr ⟨mem_univ _, Neighborhood.sat_signAt x hi, ?_⟩, ?_⟩
    · change (T ∪ A) ∩ W = A
      rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp hd,
        inter_eq_left.mpr ha, empty_union]
    · change (T ∪ A) \ W = T
      ext v
      simp only [mem_sdiff, mem_union]
      exact ⟨fun h ↦ h.1.resolve_right (mt (fun hv ↦ ha hv) h.2),
        fun h ↦ ⟨Or.inl h, mem_compl.mp (hs h)⟩⟩

theorem cell_sum (x : Assignment n) (m : ℕ) (hk : 2 ≤ k)
    (ha : A ⊆ W) (hb : B ⊆ A) (ht : A.card = 2) (hn : B.Nonempty) :
    ∑ c ∈ cell k x W A B, intensity m x c = entryRate k m W := by
  rw [entryRate, ← cell_card x hk ha hb ht, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun c hc ↦ ?_
  rw [intensity, (mem_filter.mp hc).2.1, ite_eq_left hn]

end

end

end Papers.arxiv_2611_05981.Witness
