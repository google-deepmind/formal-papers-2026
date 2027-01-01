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

public import Papers.arxiv_2611_05981.ObstructionRoots
public import Papers.arxiv_2611_05981.ObstructionSample
public import Papers.arxiv_2611_05981.RowLabels
public import Papers.arxiv_2611_05981.RowSplitMark
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# One forced variable and a specified child in a rare scope
-/

namespace Papers.arxiv_2611_05981.Obstruction

public section

noncomputable section

open Finset Real

open LocalRepair Augmentation

variable {n k m t : ℕ} {d : FormulaDraw n k m} {x : Assignment n}
  {K I J : Finset (Fin m)} {U : Finset (Fin n)} {v : Fin n}

theorem choose_step (hk : 1 ≤ k) (hkn : k ≤ n) :
    ((n - 1).choose (k - 1) : ℝ) = (n.choose k : ℝ) * (k / (n : ℝ)) := by
  have hn : 0 < n := by omega
  rw [← mul_div_assoc, eq_div_iff (by positivity), mul_comm]
  have he : n * (n - 1).choose (k - 1) = n.choose k * k := by
    simpa using (Nat.choose_mul (n := n) hk).symm
  exact_mod_cast he

theorem choose_pair_le (hk : 2 ≤ k) (hkn : k ≤ n) :
    ((n - 2).choose (k - 2) : ℝ) ≤ (n.choose k : ℝ) * (k / (n : ℝ)) ^ 2 := by
  have hl : ((k - 1 : ℕ) : ℝ) / (n - 1 : ℕ) ≤ (k : ℝ) / n := by
    have hn : 0 < n := by omega
    have hp : 0 < n - 1 := by omega
    rw [div_le_div_iff₀ (by positivity) (by positivity), Nat.cast_sub (by omega : 1 ≤ k),
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    linarith only [Nat.cast_le (α := ℝ) |>.mpr hkn]
  change (((n - 1) - 1).choose ((k - 1) - 1) : ℝ) ≤ _
  rw [choose_step (by omega) (by omega), choose_step (by omega) hkn, sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left hl (by positivity)

/-- Oriented parent and distinct child, with too few good roots in the scope. -/
@[expose] def rare (x : Assignment n) (A : Finset (Fin n)) (u w : Fin n)
    (c : RandomClause n k) : Prop :=
  Forces (drawClause c) x u ∧ w ≠ u ∧ w ∈ (drawClause c).vars ∧
    (((drawClause c).vars ∩ A).card : ℝ) < k / 32

open scoped Classical in
theorem rare_count {A : Finset (Fin n)} {u w : Fin n} (hk : 32 ≤ k) (hkn : k ≤ n)
    (ha : (n : ℝ) / 2 ≤ A.card) (hu : u ∉ A) (hw : w ∉ A) (x : Assignment n) :
    (#{c : RandomClause n k | rare x A u w c} : ℝ) ≤
      ((n - 2).choose (k - 2) : ℝ) * exp (-(k : ℝ) / 4) := by
  by_cases hwu : w = u
  · subst w
    simp only [rare, ne_eq, not_true_eq_false, false_and, and_false, filter_false,
      card_empty, Nat.cast_zero]
    positivity
  let S := (univ.erase u).erase w
  have hc : S.card = n - 2 := by
    rw [show S = (univ.erase u).erase w from rfl, card_erase_of_mem (by simp [hwu]),
      card_erase_of_mem (mem_univ _), card_fin]
    omega
  have hs : A ⊆ S := fun i hi ↦ mem_erase.mpr
    ⟨fun e ↦ hw (e ▸ hi), mem_erase.mpr ⟨fun e ↦ hu (e ▸ hi), mem_univ _⟩⟩
  have hm : (S.card : ℝ) / 2 ≤ A.card :=
    le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega : S.card ≤ n))
      (by norm_num)) ha
  have hb := few_roots hk (by omega : k - 2 ≤ S.card) hs hm
  rw [hc] at hb
  refine le_trans (Nat.cast_le.mpr (card_le_card_of_injOn
    (fun c : RandomClause n k ↦ ((drawClause c).vars.erase u).erase w) ?_ ?_)) hb
  · intro c h
    obtain ⟨hf, _, hwc, hl⟩ := (mem_filter.mp h).2
    let r : RowClause k x u := ⟨c, hf⟩
    have hw' : w ∈ (drawClause c).vars.erase u := mem_erase.mpr ⟨hwu, hwc⟩
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨erase_subset_erase _ (erase_subset_erase _
      (subset_univ _)), ?_⟩, lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card ?_)) hl⟩
    · rw [card_erase_of_mem hw']
      exact congrArg (· - 1) (rowPartners_card r)
    · exact inter_subset_inter ((erase_subset _ _).trans (erase_subset _ _)) (Subset.refl _)
  · intro c hc d hd he
    obtain ⟨hf, _, hwc, _⟩ := (mem_filter.mp hc).2
    obtain ⟨hg, _, hwd, _⟩ := (mem_filter.mp hd).2
    have he' : rowPartners (⟨c, hf⟩ : RowClause k x u) =
        rowPartners (⟨d, hg⟩ : RowClause k x u) := by
      exact (insert_erase (mem_erase.mpr ⟨hwu, hwc⟩)).symm.trans
        ((congrArg (insert w) he).trans (insert_erase (mem_erase.mpr ⟨hwu, hwd⟩)))
    exact congrArg Subtype.val (rowPartners_injective he')

end

end

end Papers.arxiv_2611_05981.Obstruction
