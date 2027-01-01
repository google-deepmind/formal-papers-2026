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

public import Papers.arxiv_2611_05981.PlantSample

/-!
# Intensity of clauses forcing a variable with two partners
-/

namespace Papers.arxiv_2611_05981.Planted

public section

noncomputable section

open Finset Real CoreLaw

variable {n k m j q r l h : ℕ} {U W S R V A L B : Finset (Fin n)} {v w : Fin n}
  {x y : Assignment n} {c : RandomClause n k} {d : FormulaDraw n k j}
  {ε κ N η α u ξ T ρ : ℝ}

open AuxiliaryCore Filter
open scoped Topology
open ForcingDrift
variable {i s : ℕ}

open LocalRepair
open Witness (intensity unitRate points)

/-- A clause containing at least three members of A. -/
@[expose] def triple (A : Finset (Fin n)) (c : RandomClause n k) :=
  3 ≤ ((drawClause c).vars ∩ A).card

instance (A : Finset (Fin n)) (c : RandomClause n k) : Decidable (triple A c) := by
  unfold triple
  infer_instance

theorem erase_small (hc : Forces (drawClause c) x v) (hv : v ∈ A) (he : ¬triple A c) :
    (((drawClause c).vars.erase v) ∩ A.erase v).card ≤ 1 := by
  have hs : (drawClause c).vars.erase v ∩ A.erase v =
      ((drawClause c).vars ∩ A).erase v := by
    ext w
    simp only [mem_inter, mem_erase]
    tauto
  rw [hs, card_erase_of_mem (mem_inter.mpr ⟨Witness.force_in hc, hv⟩)]
  unfold triple at he
  omega

theorem few_forcing (hk : Large k) (hn : k ≤ n) (x : Assignment n)
    (ha : radius k n ≤ A.card) (hv : v ∈ A) :
    (#{c : RandomClause n k | Forces (drawClause c) x v ∧ ¬triple A c} : ℝ) ≤
      ((n - 1).choose (k - 1) : ℝ) / 2 := by
  have hk' := hk.hk
  have hs : k - 1 ≤ (univ.erase v).card := by
    rw [card_erase_of_mem (mem_univ _), card_fin]
    omega
  have hh := few_partners (by omega : 0 < k - 1) hs
    (erase_subset_erase v (subset_univ _)) (partner_range hk hn ha hv)
  rw [card_erase_of_mem (mem_univ _), card_fin] at hh
  refine le_trans (Nat.cast_le.mpr (card_le_card_of_injOn
    (fun c : RandomClause n k ↦ (drawClause c).vars.erase v) ?_ ?_)) hh
  · intro c hc
    obtain ⟨hf, he⟩ := (mem_filter.mp hc).2
    exact mem_filter.mpr ⟨rowPartners_mem (z := x) (v := v) ⟨c, hf⟩, erase_small hf hv he⟩
  · intro c hc d hd he
    exact congrArg Subtype.val (rowPartners_injective
      (a₁ := (⟨c, (mem_filter.mp hc).2.1⟩ : RowClause k x v))
      (a₂ := ⟨d, (mem_filter.mp hd).2.1⟩) he)

theorem few_intensity (hk : Large k) (hn : k ≤ n) (x : Assignment n)
    (ha : radius k n ≤ A.card) (hv : v ∈ A) (m : ℕ) :
    ∑ c : RandomClause n k with Forces (drawClause c) x v ∧ ¬triple A c, intensity m x c ≤
      Witness.rate n k m / 2 := by
  have hh := mul_le_mul_of_nonneg_right (few_forcing hk hn x ha hv)
    (Witness.unit_nonneg n k m)
  rw [div_mul_eq_mul_div, Witness.unit_rate (by have := hk.hk; omega : 0 < k) hn] at hh
  rw [← nsmul_eq_mul, ← sum_const] at hh
  refine le_trans (le_of_eq (sum_congr rfl ?_)) hh
  intro c hc
  have hf := (mem_filter.mp hc).2.1
  rw [Witness.intensity, hf, ite_eq_left (singleton_nonempty _)]

theorem few_in_set (hk : Large k) (hn : k ≤ n) (x : Assignment n)
    (ha : radius k n ≤ A.card) (hb : B ⊆ A) (m : ℕ) :
    ∑ c : RandomClause n k with points x B c ∧ ¬triple A c, Witness.intensity m x c ≤
      B.card * (Witness.rate n k m / 2) := by
  let g (v : Fin n) (c : RandomClause n k) :=
    if Forces (drawClause c) x v ∧ ¬triple A c then Witness.intensity m x c else 0
  have hg (v : Fin n) (c : RandomClause n k) : 0 ≤ g v c :=
    ite_nonneg (Witness.intensity_nonneg ..) le_rfl
  rw [← nsmul_eq_mul, ← sum_const]
  refine le_trans ?_ (sum_le_sum fun v hv ↦ few_intensity hk hn x ha (hb hv) m)
  simp only [sum_filter]
  change _ ≤ ∑ v ∈ B, ∑ c, g v c
  rw [sum_comm]
  refine sum_le_sum fun c _ ↦ ?_
  split
  · next he =>
      obtain ⟨⟨v, hv, hf⟩, ht⟩ := he
      exact le_trans (le_of_eq (show Witness.intensity m x c = g v c from
        (ite_eq_left ⟨hf, ht⟩).symm)) (single_le_sum (fun w _ ↦ hg w c) hv)
  · exact sum_nonneg fun v _ ↦ hg v c

/-- A hit on B is a clause forcing a member of B inside a triple from A. -/
@[expose] def covers (x : Assignment n) (A B : Finset (Fin n)) (c : RandomClause n k) :=
  points x B c ∧ triple A c

instance (x : Assignment n) (A B : Finset (Fin n)) (c : RandomClause n k) :
    Decidable (covers x A B c) := by unfold covers; infer_instance

theorem hit_rate (hk : Large k) (hn : k ≤ n) (x : Assignment n)
    (ha : radius k n ≤ A.card) (hb : B ⊆ A) (m : ℕ) :
    B.card * (Witness.rate n k m / 2) ≤
      ∑ c : RandomClause n k with covers x A B c, Witness.intensity m x c := by
  have hk' : 0 < k := by have := hk.hk; omega
  have he := sum_filter_add_sum_filter_not
    (univ.filter (points x B (k := k))) (triple A) (Witness.intensity m x)
  rw [filter_filter, filter_filter, Witness.points_sum hk' hn] at he
  unfold covers
  linarith only [he, few_in_set hk hn x ha hb m]

theorem covers_pr (hk : Large k) (hn : k ≤ n) (x : Assignment n)
    (ha : radius k n ≤ A.card) (hb : B ⊆ A) (m : ℕ) (hk' : 0 < k) :
    B.card * (Witness.rate n k m / 2) ≤ m * (single hk' hn x).pr (covers x A B) := by
  refine (hit_rate hk hn x ha hb m).trans_eq ?_
  simp only [CoreLaw.Dist.pr, single, mul_sum, Witness.intensity_eq hk' hn]
  exact sum_congr (by ext; simp) fun _ _ ↦ rfl

end

end

end Papers.arxiv_2611_05981.Planted
