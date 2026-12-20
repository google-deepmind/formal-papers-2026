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

public import Papers.arxiv_2611_05981.CoreFixed
public import Papers.arxiv_2611_05981.CoreTests

/-!
# Conditional law on surviving clause labels
-/

namespace Papers.arxiv_2611_05981.CoreLaw

public section

noncomputable section

open Finset Real

open PoissonSupport Augmentation

variable {n d k : ℕ} {U V T H : Finset (Fin n)} {v : Fin n}
  {r : Fin n → Row n}

open scoped Classical in
theorem marks_left (d : ℕ) (hv : v ∈ U) (T : Finset (Fin n)) :
    (univ.filter fun e : Mark d U v ↦ e.val ⊆ (U.erase v) \ T).card =
      (U.card - 1 - (U.erase v ∩ T).card).choose d := by
  rw [← card_erase_of_mem hv, inter_comm (U.erase v), ← card_sdiff, ← card_powersetCard]
  refine card_bij (fun s _ ↦ s.val) ?_ ?_ ?_
  · intro s hs
    exact mem_powersetCard.mpr ⟨(mem_filter.mp hs).2, (mem_powersetCard.mp s.property).2⟩
  · exact fun _ _ _ _ he ↦ Subtype.ext he
  · intro s hs
    obtain ⟨hh, hc⟩ := mem_powersetCard.mp hs
    exact ⟨⟨s, mem_powersetCard.mpr ⟨hh.trans sdiff_subset, hc⟩⟩,
      mem_filter.mpr ⟨mem_univ _, hh⟩, rfl⟩

theorem mark_hit (hd : d ≤ U.card - 1) (hv : v ∈ U) (T : Finset (Fin n)) :
    let := marks hd v
    (equal (Mark d U v)).pr (fun e ↦ ¬e.val ⊆ U.erase v \ T) =
      meetProb (U.card - 1) d (U.erase v ∩ T).card := by
  intro h
  let p := equal (Mark d U v)
  have hs := p.split (fun _ ↦ True) (fun e ↦ e.val ⊆ U.erase v \ T)
  simp only [Dist.all, true_and] at hs
  have hx : Fintype.card (Mark d U v) = (U.card - 1).choose d := by
    rw [Fintype.card_coe, card_powersetCard, card_erase_of_mem hv]
  have hp : (((U.card - 1).choose d : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hd).ne'
  unfold p at hs
  rw [eq_sub_of_add_eq' hs.symm, meetProb, sub_div, div_self hp, equal_pr, hx,
    ← marks_left d hv T]
  congr 5

theorem fixed_hit (hd : d ≤ U.card - 1) (j : Fin n → ℕ) (hv : v ∈ U)
    (T : Finset (Fin n)) :
    (fixed hd j v).pr (Meets U T v) =
      meetProb (U.card - 1) d (U.erase v ∩ T).card ^ (j v) := by
  let := marks hd v
  rw [fixed_pr]
  have hg := tests (fun _ : Fin (j v) ↦ equal (Mark d U v)) univ
    (fun _ e ↦ ¬e.val ⊆ U.erase v \ T)
  simp only [mark_hit hd hv T, prod_const, card_univ, Fintype.card_fin, mem_univ,
    forall_const] at hg
  refine Eq.trans (Dist.congr _ (fun z ↦ ?_)) hg
  rw [Meets, profile, cap_zero, Multiset.card_eq_zero, inside, Multiset.filter_eq_nil]
  exact bag_all _ _

theorem fixed_count (hd : d ≤ U.card - 1) (j : Fin n → ℕ) (v : Fin n)
    (P : Row n → Prop) (b : Fin 3) :
    (fixed hd j v).pr (fun y ↦ y.degree (U.erase v) = b ∧ P y) =
      if cap (j v) = b then (fixed hd j v).pr P else 0 := by
  rw [fixed_pr, fixed_pr]
  by_cases h : cap (j v) = b
  · rw [ite_eq_left h]
    exact Dist.congr _ fun z ↦ by rw [fixed_degree, h]; simp
  · rw [ite_eq_right h]
    exact Dist.zero (fun z ↦ by rw [fixed_degree]; simp [h]) _

theorem fixed_deg_pr (hd : d ≤ U.card - 1) (j : Fin n → ℕ) (v : Fin n) (b : Fin 3) :
    (fixed hd j v).pr (fun y ↦ y.degree (U.erase v) = b) =
      if cap (j v) = b then 1 else 0 := by
  simpa only [and_true, Dist.all] using fixed_count hd j v (fun _ ↦ True) b

theorem fixed_meetings (hd : d ≤ U.card - 1) (j : Fin n → ℕ) :
    Meetings (fixed hd j) U d := by
  refine ⟨hd, ?_, ?_⟩
  · intro v hv T
    rw [fixed_count, fixed_deg_pr, fixed_hit hd j hv]
    split
    next h =>
      rw [one_mul, cap_one _ |>.mp h, pow_one]
    · rw [zero_mul]
  · intro v hv T
    rw [fixed_count, fixed_deg_pr, fixed_hit hd j hv]
    split
    next h =>
      rw [one_mul]
      exact pow_le_pow_of_le_one (meet_nonneg _ _ _) (meet_le_one hd _) ((cap_two _).mp h)
    · simp

end

end

end Papers.arxiv_2611_05981.CoreLaw
