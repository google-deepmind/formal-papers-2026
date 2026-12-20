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

public import Papers.arxiv_2611_05981.CoreSeries

/-!
# Thinning inside a fixed candidate core
-/

namespace Papers.arxiv_2611_05981.CoreLaw

public section

noncomputable section

open Finset Real

open PoissonSupport SoftField Augmentation Neighborhood
open MeasureTheory
open scoped NNReal ENNReal

variable {n d k : ℕ} {U V T H : Finset (Fin n)} {v : Fin n}
  {r : Fin n → Row n}
  {a : ℝ≥0} {h : d + 1 ≤ n}

/-- Per-row mean when j possible partners remain. -/
@[expose] def mean (n d : ℕ) (a : ℝ≥0) (j : ℕ) :=
  (j.choose d : ℝ) * (a / ((n - 1).choose d : ℝ))

theorem mean_nonneg (n d : ℕ) (a : ℝ≥0) (j : ℕ) : 0 ≤ mean n d a j := by
  unfold mean
  positivity

theorem mean_mono (n d : ℕ) (a : ℝ≥0) : Monotone (mean n d a) := by
  intro i j hij
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_choose d hij))
    (by positivity)

/-- Intensities after discarding all partner sets not contained in U. -/
@[expose] def retainedRate (a : ℝ≥0) (U : Finset (Fin n)) (s : Partners d v) :=
  if s.val ⊆ U then rate a v s else 0

theorem retained_nonneg (a : ℝ≥0) (U : Finset (Fin n)) (s : Partners d v) :
    0 ≤ retainedRate a U s := ite_nonneg (rate_pos a s) le_rfl

theorem retained_card (d : ℕ) (hu : U ⊆ univ.erase v) :
    (univ.filter fun s : Partners d v ↦ s.val ⊆ U).card = U.card.choose d := by
  rw [← card_powersetCard]
  refine card_bij (fun s _ ↦ s.val) ?_ ?_ ?_
  · intro s hs
    exact mem_powersetCard.mpr ⟨(mem_filter.mp hs).2, (mem_powersetCard.mp s.property).2⟩
  · exact fun _ _ _ _ he ↦ Subtype.ext he
  · intro s hs
    obtain ⟨hh, hc⟩ := mem_powersetCard.mp hs
    exact ⟨⟨s, mem_powersetCard.mpr ⟨hh.trans hu, hc⟩⟩, mem_filter.mpr ⟨mem_univ _, hh⟩, rfl⟩

theorem retained_sum (d : ℕ) (a : ℝ≥0) (hu : U ⊆ univ.erase v) :
    ∑ s : Partners d v, retainedRate a U s = mean n d a U.card := by
  unfold retainedRate
  rw [← sum_filter]
  simp only [rate, card_partners, sum_const, nsmul_eq_mul, retained_card d hu, mean]

theorem retained_less (d : ℕ) (a : ℝ≥0) (hu : U ⊆ univ.erase v) (hv : V ⊆ U) :
    ∑ s : Partners d v with ¬s.val ⊆ V, retainedRate a U s =
      mean n d a U.card - mean n d a V.card := by
  rw [← retained_sum d a hu, ← retained_sum d a (hv.trans hu), ← sum_sub_distrib, sum_filter]
  refine sum_congr rfl fun s _ ↦ ?_
  by_cases hs : s.val ⊆ V
  · simp [retainedRate, hs, hs.trans hv]
  · simp [retainedRate, hs]

theorem capped_law (h : d + 1 ≤ n) (a : ℝ≥0) (hu : U ⊆ univ.erase v)
    (P : Fin 3 → Prop) : (source h a v).pr (fun y ↦ P (y.degree U)) =
      ∑' j, term (mean n d a U.card) (mean n d a U.card) (fun j ↦ P (cap j)) j := by
  classical
  let f : Multiset (Partners d v) → Prop := fun s ↦ P (cap s.card)
  have he := all_terms (p := fun s : Partners d v ↦ retainedRate a U s)
    (retained_nonneg a U) (fun j ↦ P (cap j)) (fun _ ↦ True)
  simp only [implies_true, and_true, filter_true, retained_sum d a hu] at he
  rw [source_pr, ← he]
  exact thin (rate_pos a) (fun s : Partners d v ↦ s.val ⊆ U) (hit_probe f)

theorem same (h : d + 1 ≤ n) (a : ℝ≥0) :
    Same (source h a) (actual n) (source h a) (nested n) := by
  intro U i hi f
  simp only [actual, nested]
  rw [capped_law h a (erase_subset_erase _ (subset_univ _)), capped_law h a (segment_sub _ _),
    card_erase_of_mem hi, segment_card _ (Nat.sub_le_sub_right
      ((card_le_univ _).trans_eq (Fintype.card_fin _)) _)]

theorem capped_zero (h : d + 1 ≤ n) (a : ℝ≥0) (hu : U ⊆ univ.erase v) :
    (source h a v).pr (fun y ↦ y.degree U = 0) = exp (-mean n d a U.card) := by
  rw [capped_law h a hu (· = 0), tsum_eq_single 0]
  · simp [term, cap_zero]
  · intro j hj
    simp [term, cap_zero, hj]

theorem capped_one (h : d + 1 ≤ n) (a : ℝ≥0) (hu : U ⊆ univ.erase v) :
    (source h a v).pr (fun y ↦ y.degree U = 1) =
      mean n d a U.card * exp (-mean n d a U.card) := by
  rw [capped_law h a hu (· = 1), tsum_eq_single 1]
  · simp [term, cap_one, mul_comm]
  · intro j hj
    simp [term, cap_one, hj]

theorem hit_law (h : d + 1 ≤ n) (a : ℝ≥0) (hu : U ⊆ univ.erase v)
    (hv : V ⊆ U) (P : Fin 3 → Prop) :
    (source h a v).pr (fun y ↦ P (y.degree U) ∧ y.degree V = 0) =
      ∑' j, term (mean n d a U.card) (mean n d a U.card - mean n d a V.card)
        (fun j ↦ P (cap j)) j := by
  classical
  let f : Multiset (Partners d v) → Prop :=
    fun s ↦ P (cap s.card) ∧ ∀ e ∈ s, ¬e.val ⊆ V
  have ht := thin (rate_pos a) (fun e : Partners d v ↦ e.val ⊆ U) (hit_probe f)
  have he := all_terms (p := fun s : Partners d v ↦ retainedRate a U s)
    (retained_nonneg a U) (fun j ↦ P (cap j)) (fun e ↦ ¬e.val ⊆ V)
  rw [retained_sum d a hu, retained_less d a hu hv] at he
  rw [source_pr, ← he]
  refine Eq.trans ?_ ht
  exact congrArg (avg (weight (rate a v))) (funext fun c ↦ by
    have hx : cap (inside V (bag c.2)).card = 0 ↔
        ∀ e ∈ inside U (bag c.2), ¬e.val ⊆ V := by
      rw [cap_zero, Multiset.card_eq_zero, ← inside_inside _ hv, inside, Multiset.filter_eq_nil]
    simp only [hit, profile, hx, f]
    congr 1)

end

end

end Papers.arxiv_2611_05981.CoreLaw
