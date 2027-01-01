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

public import Papers.arxiv_2611_05981.RepairStarTree
public import Papers.arxiv_2611_05981.RepairStarMass
import Mathlib.Tactic.Positivity

/-!
# Counting failures of the depth-one construction

Each failed root either has too many forcing clauses or has a forcing
clause with too few available leaves. Every forcing clause is charged to
only one root.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset Augmentation

variable {n k m : ℕ}

private noncomputable def leafCharge (z : Assignment n) (s : ℕ) (S : Multiset (RandomClause n k))
    (c : RandomClause n k) : ℝ :=
  (if forcesIn z univ c then (1 : ℝ) / s else 0) + if starMark z s S c then 1 else 0

private theorem leafCharge_nonneg (z : Assignment n) (s : ℕ) (S : Multiset (RandomClause n k))
    (c : RandomClause n k) : 0 ≤ leafCharge z s S c := by
  unfold leafCharge
  split_ifs <;> positivity

open scoped Classical in
private theorem star_loss_root (z : Assignment n) (v : Fin n) (d : FormulaDraw n k m)
    (hs : 0 < ⌊Real.log k ^ 6⌋₊) :
    (if treeExists 1 z v (bag d) then (0 : ℝ) else 1) ≤
      ∑ i ∈ univ.filter (fun i ↦ Forces (drawClause (d i)) z v),
        leafCharge z ⌊Real.log k ^ 6⌋₊ (bag d) (d i) := by
  let s := ⌊Real.log k ^ 6⌋₊
  let J := univ.filter fun i ↦ Forces (drawClause (d i)) z v
  by_cases hc : J.card < s
  · by_cases hf : ∀ c ∈ bag d, Forces (drawClause c) z v →
        s ≤ ((drawClause c).vars \ forcedVars z (bag d)).card
    · rw [ite_eq_left (treeExists_star z v (bag d) (by rw [countP_bag]; exact hc) hf)]
      exact sum_nonneg fun i _ ↦ leafCharge_nonneg _ _ _ _
    push Not at hf
    obtain ⟨c, hmem, hforce, hlt⟩ := hf
    obtain ⟨i, _, hi⟩ := Multiset.mem_sum.mp hmem
    obtain rfl := Multiset.mem_singleton.mp hi
    have hi : i ∈ J := mem_filter.mpr ⟨mem_univ _, hforce⟩
    have hm : starMark z s (bag d) (d i) := ⟨card_eq_one.mpr ⟨v, hforce⟩, hlt⟩
    refine le_trans ?_ (single_le_sum (fun i _ ↦ leafCharge_nonneg z s (bag d) (d i)) hi)
    rw [leafCharge, ite_eq_left hm]
    refine le_trans ?_ (le_add_of_nonneg_left ?_)
    · split <;> simp
    · split <;> positivity
  · refine le_trans ?_ (sum_le_sum (s := J) (f := fun _ ↦ (1 : ℝ) / s) ?_)
    · rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
      have ht : (1 : ℝ) ≤ J.card / (s : ℝ) :=
        (one_le_div (Nat.cast_pos.mpr hs)).mpr (Nat.cast_le.mpr (le_of_not_gt hc))
      split
      · exact zero_le_one.trans ht
      · exact ht
    · intro i hi
      have hf : forcesIn z univ (d i) := ⟨v, mem_univ _, (mem_filter.mp hi).2⟩
      rw [leafCharge, ite_eq_left hf]
      exact le_add_of_nonneg_right (by split <;> simp)

private theorem leafCharge_sum (z : Assignment n) (s : ℕ) (S : Multiset (RandomClause n k))
    (c : RandomClause n k) :
    (∑ v, if Forces (drawClause c) z v then leafCharge z s S c else 0) ≤ leafCharge z s S c := by
  by_cases hf : forcesIn z univ c
  · obtain ⟨v, _, hv⟩ := hf
    rw [sum_eq_single v, ite_eq_left hv]
    · intro u _ hne
      exact ite_eq_right fun h ↦ hne (singleton_injective (h.symm.trans hv))
    · simp
  have h (v) : ¬ Forces (drawClause c) z v := fun hv ↦ hf ⟨v, mem_univ _, hv⟩
  simp only [h, ↓reduceIte, sum_const_zero]
  exact leafCharge_nonneg _ _ _ _

open scoped Classical in
/-- A deterministic bound on the number of roots lacking a depth-one tree. -/
theorem starLoss_le (z : Assignment n) (d : FormulaDraw n k m) (hs : 0 < ⌊Real.log k ^ 6⌋₊) :
    (∑ v : Fin n, if treeExists 1 z v (bag d) then (0 : ℝ) else 1) ≤
      ∑ i, ((if forcesIn z univ (d i) then (1 : ℝ) / ⌊Real.log k ^ 6⌋₊ else 0) +
        if starMark z ⌊Real.log k ^ 6⌋₊ (bag d) (d i) then 1 else 0) := by
  refine le_trans (sum_le_sum fun v _ ↦ star_loss_root z v d hs) ?_
  simp only [sum_filter]
  rw [sum_comm]
  exact sum_le_sum fun _ _ ↦ leafCharge_sum _ _ _ _

end

end Papers.arxiv_2611_05981.LocalRepair
