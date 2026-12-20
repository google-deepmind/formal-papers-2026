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

public import Papers.arxiv_2611_05981.GraphPartners

/-!
# Expected fraction of a fixed-radius ball seen by a uniform second root
-/

namespace Papers.arxiv_2611_05981.GraphLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

open Augmentation

variable {n k m d N : ℕ}

/-- Fraction of labels within distance r. -/
@[expose] def portion (r : ℕ) (F : Instance n k) (i : Fin n) :=
  ((variableBall (neighbors F) r i).card : ℝ) / n

theorem portion_mem (r : ℕ) (F : Instance n k) (i : Fin n) :
    portion r F i ∈ Set.Icc (0 : ℝ) 1 := by
  have hn := i.pos
  unfold portion
  refine ⟨by positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
  exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin n)

/-- Indicator of two labels at distance at most r. -/
@[expose] def closePair (r : ℕ) (F : Instance n k) (i j : Fin n) : ℝ :=
  if j ∈ variableBall (neighbors F) r i then 1 else 0

theorem closePair_pos (r : ℕ) (F : Instance n k) (i j : Fin n) :
    0 ≤ closePair r F i j := ite_nonneg zero_le_one le_rfl

theorem closePair_eq (hn : 0 < n) (r : ℕ) (F : Instance n k) (i : Fin n) :
    E (uniformIdx hn) (closePair r F i) = portion r F i := by
  simp only [E, uniformIdx, closePair, mul_ite, mul_one, mul_zero, ← sum_filter,
    filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, ← div_eq_mul_inv, portion]

theorem portion_rebuild (hn : 0 < n) (v : Fin (n + 1)) (y : FormulaDraw n (d + 1) m)
    (x : Fin N → Ordered n d) (r : ℕ) :
    portion (r + 1) (rebuild v y x) v ≤
      1 / (n + 1 : ℝ) + singleCost (portion r (bag y)) (partners x) := by
  let B := fun j ↦ variableBall (neighbors (bag y)) r (partners x j)
  have hc : ((variableBall (neighbors (rebuild v y x)) (r + 1) v).card : ℝ) ≤
      (∑ j, ((B j).card : ℝ)) + 1 := by
    rw [ball_restore, card_insert_of_notMem (skip_out _ _), card_map]
    exact_mod_cast Nat.add_le_add_right
      (show (univ.biUnion B).card ≤ ∑ j, (B j).card from card_biUnion_le) 1
  rw [portion, Nat.cast_succ]
  refine (div_le_div_of_nonneg_right hc (by positivity)).trans ?_
  rw [add_div, add_comm]
  refine add_le_add le_rfl ?_
  unfold singleCost portion
  rw [← sum_div]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

theorem portion_ordered (hn : 0 < n) (h : d ≤ n) (v : Fin (n + 1))
    (y : FormulaDraw n (d + 1) m) (r N : ℕ) :
    E (iid (ordered h) N) (fun x ↦ portion (r + 1) (rebuild v y x) v) ≤
      1 / (n + 1 : ℝ) + ratio n d N *
        (↑(N * d) * E (uniformIdx hn) (portion r (bag y))) := by
  refine (E_mono fun x _ ↦ portion_rebuild hn v y x r).trans ?_
  rw [E_add, E_const, ← singleCost_eq]
  exact add_le_add le_rfl (partners_le hn h _ _
    (fun _ ↦ sum_nonneg fun _ _ ↦ (portion_mem _ _ _).1) (fun _ ↦ le_rfl))

end

end

end Papers.arxiv_2611_05981.GraphLaw
