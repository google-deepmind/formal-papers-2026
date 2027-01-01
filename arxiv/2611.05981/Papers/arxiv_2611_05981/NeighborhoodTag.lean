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

public import Papers.arxiv_2611_05981.NeighborhoodCutoff

/-!
# Weights of collision-free labelled rows
-/

namespace Papers.arxiv_2611_05981.Neighborhood

public section

noncomputable section

open Real Finset SoftField TreeFlow Augmentation LocalRepair

variable {n k j : ℕ} {z : Assignment n} {v u : Fin n} {B V : Finset (Fin n)}
  {μ : ℝ} {b : ℕ}

/-- An ordered list of active clause patterns at one vertex. -/
abbrev Signs (k : ℕ) := Cloud ↥(active (k - 1))

/-- Give every sign pattern in a row its own ordered scope. -/
@[expose] def tag (s : Signs k) (d : Fin s.1 → RowClause k z v) : Cloud (Item k z v) :=
  ⟨s.1, fun i ↦ (d i, s.2 i)⟩

/-- Reindex a labelled row by its pattern list and its scope tuple. -/
@[expose] def tagEquiv (k : ℕ) (z : Assignment n) (v : Fin n) :
    (Σ s : Signs k, Fin s.1 → RowClause k z v) ≃ Cloud (Item k z v) where
  toFun x := tag x.1 x.2
  invFun x := ⟨⟨x.1, fun i ↦ (x.2 i).2⟩, fun i ↦ (x.2 i).1⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem entry_clean {c : RowClause k z v} (hv : v ∉ B) (hB : B ⊆ V)
    (hc : Disjoint (rowPartners c) V) (s : ↥(active (k - 1))) :
    entry μ B (z := z) (v := v) (k := k) (c, s) = per n k μ := by
  have h : Disjoint (drawClause c.val).vars B := by
    rw [← insert_erase (row_parent c), disjoint_insert_left]
    exact ⟨hv, hc.mono_right hB⟩
  exact ite_eq_left h

theorem Scale.tag_weight (h : Scale n k b μ) (hv : v ∉ B) (hB : B ⊆ V)
    (s : Signs k) {d : Fin s.1 → RowClause k z v} (hd : RowClean z v V d) :
    weight (fun _ ↦ μ) s / (Fintype.card (RowClause k z v) : ℝ) ^ s.1 ≤
      weight (entry μ B) (tag s d) := by
  let N := Fintype.card (RowClause k z v)
  have he : ∏ i, entry μ B ((tag s d).2 i) = μ ^ s.1 / (N : ℝ) ^ s.1 := by
    rw [← div_pow, ← card_fin s.1, ← prod_const]
    exact prod_congr rfl fun i _ ↦ (entry_clean hv hB (hd.1 i) (s.2 i)).trans
      (per_card h.hk z v μ)
  have ht : (∑' _ : ↥(active (k - 1)), μ) = (active (k - 1)).card * μ := by simp
  rw [weight, weight, he, ht, prod_const, card_fin, mul_div_assoc]
  have hh := entry_bound h.hk h.hkn h.pos z v B
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (exp_le_exp.mpr (neg_le_neg hh)) (Nat.cast_nonneg _))
    (div_nonneg (pow_nonneg h.pos _) (by positivity))

/-- Reindex the finite formula law by its sign list followed by its scope list. -/
theorem tag_sum (hu : 0 ≤ μ) (B : Finset (Fin n)) {f : Cloud (Item k z v) → ℝ}
    (hf : Pay f) : HasSum (fun s : Signs k ↦
      ∑ d : Fin s.1 → RowClause k z v, weight (entry μ B) (tag s d) * f (tag s d))
        (avg (weight (entry μ B)) f) := by
  let p := weight (entry (k := k) (z := z) (v := v) μ B)
  let g (x : Cloud (Item k z v)) := p x * f x
  have hp : Prob p := cloud_prob (entry_nn hu B) (hasSum_fintype _).summable
  have hg : HasSum (fun x ↦ g (tagEquiv k z v x)) (avg p f) :=
    (tagEquiv k z v).hasSum_iff.mpr (hp.summable hf).hasSum
  exact hg.sigma fun _ ↦ hasSum_fintype _

end

end

end Papers.arxiv_2611_05981.Neighborhood
