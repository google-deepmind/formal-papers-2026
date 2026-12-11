/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.ExponentialRecords
public import Mathlib.NumberTheory.Harmonic.Bounds

import Mathlib.Tactic

/-!
# Changing the set of candidate roots

Each root carries a fixed bit and a finite offset. Retain the bit of a
strictly winning root whenever that root remains available.
-/

namespace Papers.arxiv_2609_32357

public section

open MeasureTheory ProbabilityTheory

variable {ι : Type}

/-- The maximum offset score among roots of one polarity. -/
@[expose] noncomputable def offsetTagScore (S : Finset ι) (d : ι → ℝ) (tag : ι → Bool)
    (δ : ι → ℝ) (b : Bool) : WithBot ℝ :=
  (S.filter (fun i => tag i = b)).sup (fun i => ↑(δ i - d i))

/-- The bit of the larger tagged maximum, with ties resolved in favor of false. -/
@[expose] noncomputable def offsetTagAssignment (S : Finset ι) (d : ι → ℝ) (tag : ι → Bool)
    (δ : ι → ℝ) : Bool :=
  decide (offsetTagScore S d tag δ false < offsetTagScore S d tag δ true)

/-- A strictly winning root determines the output bit. -/
theorem offsetTagAssignment_eq_tag_of_strict_max {S : Finset ι} {d : ι → ℝ} {tag : ι → Bool}
    {δ : ι → ℝ} {i : ι} (hi : i ∈ S)
    (hw : ∀ j ∈ S, j ≠ i → δ j - d j < δ i - d i) : offsetTagAssignment S d tag δ = tag i := by
  have hge : (↑(δ i - d i) : WithBot ℝ) ≤ offsetTagScore S d tag δ (tag i) :=
    Finset.le_sup (s := S.filter (fun j => tag j = tag i))
      (f := fun j => (↑(δ j - d j) : WithBot ℝ)) (Finset.mem_filter.mpr ⟨hi, rfl⟩)
  have hlt : offsetTagScore S d tag δ (!tag i) < (↑(δ i - d i) : WithBot ℝ) := by
    apply (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr
    intro j hj
    obtain ⟨hjS, hjb⟩ := Finset.mem_filter.mp hj
    apply WithBot.coe_lt_coe.mpr
    refine hw j hjS (fun h => ?_)
    subst j
    exact Bool.eq_not_self _ |>.mp hjb
  rcases hb : tag i with _ | _
  · have hn := not_lt_of_ge ((by simpa only [hb, Bool.not_false] using hlt.le :
        offsetTagScore S d tag δ true ≤ ↑(δ i - d i)).trans (by simpa only [hb] using hge))
    simp [offsetTagAssignment, hn]
  · have hp := (by simpa only [hb, Bool.not_true] using hlt :
        offsetTagScore S d tag δ false < ↑(δ i - d i)).trans_le (by simpa only [hb] using hge)
    simp [offsetTagAssignment, hp]

/-- Choosing a bit by the two tagged maxima is a measurable map. -/
theorem measurable_offsetTagAssignment (S : Finset ι) (d : ι → ℝ) (tag : ι → Bool) :
    Measurable (offsetTagAssignment S d tag) := by
  classical
  let A := S.filter (fun i => tag i = false)
  let B := S.filter (fun i => tag i = true)
  let E (r : ↥B) : Set (ι → ℝ) := ⋂ s : ↥A, {δ | δ s.val - d s.val < δ r.val - d r.val}
  have he : {δ | offsetTagScore S d tag δ false < offsetTagScore S d tag δ true} =
      ⋃ r : ↥B, E r := by
    ext δ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E, Set.mem_iInter]
    constructor
    · intro h
      have hB : B.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hb
        change _ < B.sup (fun i => (↑(δ i - d i) : WithBot ℝ)) at h
        rw [hb, Finset.sup_empty] at h
        exact not_lt_bot h
      obtain ⟨r, hr, hm⟩ := Finset.exists_mem_eq_sup B hB (fun i => (↑(δ i - d i) : WithBot ℝ))
      refine ⟨⟨r, hr⟩, fun s => WithBot.coe_lt_coe.mp ?_⟩
      rw [← hm]
      exact (Finset.le_sup (s := A) (f := fun i => (↑(δ i - d i) : WithBot ℝ))
        s.property).trans_lt h
    · rintro ⟨r, hr⟩
      have hv : A.sup (fun i => (↑(δ i - d i) : WithBot ℝ)) < ↑(δ r.val - d r.val) :=
        (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr (fun s hs =>
          WithBot.coe_lt_coe.mpr (hr ⟨s, hs⟩))
      exact hv.trans_le (Finset.le_sup (s := B) (f := fun i => (↑(δ i - d i) : WithBot ℝ))
        r.property)
  have hmeas : MeasurableSet {δ | offsetTagScore S d tag δ false < offsetTagScore S d tag δ true} :=
    he ▸ MeasurableSet.iUnion (fun r => MeasurableSet.iInter (fun s => measurableSet_lt
      ((measurable_pi_apply s.val).sub_const _) ((measurable_pi_apply r.val).sub_const _)))
  apply measurable_to_countable'
  intro b
  cases b
  · convert hmeas.compl using 1
    ext δ
    exact decide_eq_false_iff_not
  · convert hmeas using 1
    ext δ
    exact decide_eq_true_iff

/-- Harmonic potential of a candidate set, averaged over the exact positive-score patterns. -/
@[expose] noncomputable def positiveRootHarmonic [Fintype ι] [DecidableEq ι] (β : ℝ)
    (d : ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ A : Finset ι, (expShiftLaw ι β).real (positiveShiftPattern d A) *
    (harmonic (A ∩ S).card : ℝ)

/-- The proportion of candidates lost is bounded by the drop in their harmonic count. -/
theorem cardinal_ratio_le_harmonic_sub {m n : ℕ} (hmn : m ≤ n) :
    ((n - m : ℕ) : ℝ) / n ≤ (harmonic n : ℝ) - (harmonic m : ℝ) := by
  induction n with
  | zero => simp [Nat.le_zero.mp hmn]
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with h | h
    · simp [h]
    · have hmn' : m ≤ n := Nat.le_of_lt_succ h
      have hsplit : n + 1 - m = (n - m) + 1 := by omega
      rw [hsplit, harmonic_succ, Rat.cast_add, Rat.cast_inv,
        Rat.cast_natCast, Nat.cast_add, Nat.cast_one, add_div]
      have hstep : ((n - m : ℕ) : ℝ) / (↑n + 1) ≤ ((n - m : ℕ) : ℝ) / n := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hn) (by linarith)
      rw [one_div]
      push_cast
      linarith [ih hmn', hstep]

/-- Adding candidate roots can only increase their expected harmonic potential. -/
theorem positiveRootHarmonic_mono [Fintype ι] [DecidableEq ι] (β : ℝ) (d : ι → ℝ) :
    Monotone (positiveRootHarmonic β d) := by
  intro A B hAB
  apply Finset.sum_le_sum
  intro P _
  have hcard : (P ∩ A).card ≤ (P ∩ B).card := Finset.card_le_card
    (fun i hi => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hi).1, hAB (Finset.mem_inter.mp hi).2⟩)
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  have h := cardinal_ratio_le_harmonic_sub hcard
  exact sub_nonneg.mp ((div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans h)

end

end Papers.arxiv_2609_32357
