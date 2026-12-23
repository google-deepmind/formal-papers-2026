/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.ExponentialShifts
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Order.Interval.Finset.Fin

/-!
# Positive shifted scores under conditioning

The conditional positive-score law used to count root changes in §4.2.2.
-/

namespace Papers.arxiv_2609_32357

public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Set Filter TauCeti TauCeti.Probability
open scoped BigOperators ENNReal

variable {ι : Type}

private def positiveShiftIntervals (d : ι → ℝ) (s : Finset ι) (i : ι) : Set ℝ := by
  classical
  exact if i ∈ s then Ioi (d i) else Iic (d i)

/-- Exactly the coordinates in `s` have positive scores after subtracting the offsets. -/
def positiveShiftPattern (d : ι → ℝ) (s : Finset ι) : Set (ι → ℝ) :=
  univ.pi (positiveShiftIntervals d s)

theorem mem_positiveShiftPattern (d : ι → ℝ) (s : Finset ι) (δ : ι → ℝ) :
    δ ∈ positiveShiftPattern d s ↔ ∀ i, (0 < δ i - d i ↔ i ∈ s) := by
  classical
  change δ ∈ univ.pi (positiveShiftIntervals d s) ↔ _
  simp only [mem_univ_pi]
  refine forall_congr' fun i ↦ ?_
  by_cases h : i ∈ s <;> simp [positiveShiftIntervals, h, sub_pos, not_lt]

theorem measurableSet_positiveShiftPattern [Countable ι] (d : ι → ℝ) (s : Finset ι) :
    MeasurableSet (positiveShiftPattern d s) := by
  classical
  refine MeasurableSet.univ_pi fun i ↦ ?_
  by_cases h : i ∈ s <;>
    simp [positiveShiftIntervals, h, measurableSet_Ioi, measurableSet_Iic]

variable [Fintype ι]

private theorem cond_expShiftLaw_box_eq_pi {β : ℝ} (hβ : 0 < β)
    (D : ι → Set ℝ) (hD : ∀ i, MeasurableSet (D i))
    (hpos : expShiftLaw ι β (univ.pi D) ≠ 0) :
    cond (expShiftLaw ι β) (univ.pi D) = Measure.pi (fun i ↦ cond (expMeasure β) (D i)) := by
  classical
  let : IsProbabilityMeasure (expMeasure β) := isProbabilityMeasure_expMeasure hβ
  let : IsProbabilityMeasure (expShiftLaw ι β) := expShiftLaw_isProbabilityMeasure ι hβ
  let : IsProbabilityMeasure (cond (expShiftLaw ι β) (univ.pi D)) :=
    cond_isProbabilityMeasure hpos
  have hfactor (i : ι) : expMeasure β (D i) ≠ 0 := by
    change Measure.pi (fun _ : ι ↦ expMeasure β) (univ.pi D) ≠ 0 at hpos
    rw [Measure.pi_pi, Finset.prod_ne_zero_iff] at hpos
    exact hpos i (Finset.mem_univ i)
  let : ∀ i, IsProbabilityMeasure (cond (expMeasure β) (D i)) :=
    fun i ↦ cond_isProbabilityMeasure (hfactor i)
  refine Measure.ext_pi fun B hB ↦ ?_
  change cond (Measure.pi (fun _ : ι ↦ expMeasure β)) (univ.pi D) (univ.pi B) = _
  rw [cond_apply (MeasurableSet.univ_pi hD), ← Set.pi_inter_distrib, Measure.pi_pi,
    Measure.pi_pi, Measure.pi_pi, ENNReal.prod_inv_distrib (fun i _ j _ _ ↦ Or.inl (hfactor i)),
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ (cond_apply (hD i) _ _).symm

/-- Given a positive-probability pattern, the positive offset scores are independent
exponentials with the original rate. -/
theorem expShiftLaw_positiveScores_cond {β : ℝ} (hβ : 0 < β)
    (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) (s : Finset ι)
    (hpos : expShiftLaw ι β (positiveShiftPattern d s) ≠ 0) :
    (cond (expShiftLaw ι β) (positiveShiftPattern d s)).map
        (fun δ (i : s) ↦ δ i - d i) = expShiftLaw s β := by
  classical
  let : IsProbabilityMeasure (expMeasure β) := isProbabilityMeasure_expMeasure hβ
  let D := positiveShiftIntervals d s
  have hD (i : ι) : MeasurableSet (D i) := by
    by_cases h : i ∈ s <;>
      simp [D, positiveShiftIntervals, h, measurableSet_Ioi, measurableSet_Iic]
  have hfactor (i : ι) : expMeasure β (D i) ≠ 0 := by
    change Measure.pi (fun _ : ι ↦ expMeasure β) (univ.pi D) ≠ 0 at hpos
    rw [Measure.pi_pi, Finset.prod_ne_zero_iff] at hpos
    exact hpos i (Finset.mem_univ i)
  let ν (i : ι) := cond (expMeasure β) (D i)
  let : ∀ i, IsProbabilityMeasure (ν i) :=
    fun i ↦ cond_isProbabilityMeasure (hfactor i)
  change (cond (expShiftLaw ι β) (univ.pi D)).map _ = _
  rw [cond_expShiftLaw_box_eq_pi hβ D hD hpos]
  change (Measure.pi ν).map _ = _
  let E : s ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  have hproj : MeasurePreserving (fun (δ : ι → ℝ) (i : s) ↦ δ i) (Measure.pi ν)
      (Measure.pi fun i : s ↦ ν i) := measurePreserving_pi_comp_embedding ν E
  have hcoord (i : s) : (ν i).map (fun z ↦ z - d i) = expMeasure β := by
    simpa only [ν, D, positiveShiftIntervals, ite_eq_left i.property] using
      map_sub_cond_expMeasure hβ (hd i)
  let : ∀ i : s, SigmaFinite ((ν i).map (fun z ↦ z - d i)) := fun i ↦ by
    rw [hcoord i]
    infer_instance
  calc
    _ = (Measure.pi fun i : s ↦ ν i).map (fun δ (i : s) ↦ δ i - d i) := by
      rw [← hproj.map_eq, Measure.map_map
        (measurable_pi_iff.mpr fun i : s ↦ (measurable_pi_apply i).sub_const _) hproj.measurable]
      rfl
    _ = Measure.pi (fun i : s ↦ (ν i).map (fun z ↦ z - d i)) :=
      Measure.pi_map_pi (μ := fun i : s ↦ ν i) (f := fun i z ↦ z - d i)
        (fun i ↦ (measurable_id.sub_const (d i)).aemeasurable)
    _ = expShiftLaw s β := congrArg Measure.pi (funext hcoord)

/-- Every coordinate is equally likely to be the unique maximum of the independent shifts. -/
theorem expShiftLaw_strictWinner_zero_real {β : ℝ} (hβ : 0 < β) (i : ι) :
    (expShiftLaw ι β).real (strictShiftWinner (fun _ ↦ 0) 0 i) =
      (Fintype.card ι : ℝ)⁻¹ := by
  classical
  let P := expShiftLaw ι β
  let : Nonempty ι := ⟨i⟩
  let : IsProbabilityMeasure P := expShiftLaw_isProbabilityMeasure ι hβ
  let : IsProbabilityMeasure (expMeasure β) := isProbabilityMeasure_expMeasure hβ
  let A : ι → Set (ι → ℝ) := strictShiftWinner (fun _ ↦ 0) 0
  have hmeas (j : ι) : MeasurableSet (A j) := measurableSet_strictShiftWinner _ _ _
  have hsymm (j : ι) : P.real (A j) = P.real (A i) := by
    let e := Equiv.swap j i
    have hp : MeasurePreserving (fun (δ : ι → ℝ) k ↦ δ (e k)) P P :=
      measurePreserving_pi_comp_embedding (fun _ : ι ↦ expMeasure β) e.toEmbedding
    have hpre : (fun (δ : ι → ℝ) k ↦ δ (e k)) ⁻¹' A j = A i := by
      ext δ
      change (∀ k, k ≠ j → δ (e k) - 0 + 0 < δ (e j) - 0) ↔
        (∀ k, k ≠ i → δ k - 0 + 0 < δ i - 0)
      have hej : e j = i := Equiv.swap_apply_left _ _
      simp only [sub_zero, add_zero, hej]
      constructor
      · intro h k hk
        obtain ⟨l, rfl⟩ := e.surjective k
        exact h l (fun hl ↦ hk (hl ▸ hej))
      · intro h k hk
        exact h (e k) (fun he ↦ hk (e.injective (he.trans hej.symm)))
    rw [← hpre, hp.measureReal_preimage (hmeas j).nullMeasurableSet]
  have hsum : ∑ j, P.real (A j) = 1 := by
    simp only [measureReal_def, ← ENNReal.toReal_sum (fun j _ ↦ measure_ne_top P (A j))]
    change (∑ j, expShiftLaw ι β (strictShiftWinner (fun _ ↦ 0) 0 j)).toReal = 1
    rw [← measure_iUnion_strictShiftWinner _ _ (le_refl _) β,
      measure_strictShiftWinner_zero hβ, ENNReal.toReal_one]
  simp only [hsymm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  change P.real (A i) = _
  rw [← one_div]
  apply (eq_div_iff (by exact_mod_cast Fintype.card_ne_zero)).2
  simpa only [mul_comm] using hsum

/-- A deletion is a record if its value exceeds all entries scheduled for later deletion. -/
def removalRecordEvent {q : ℕ} (i : Fin q) : Set (Fin q → ℝ) :=
  {δ | ∀ j, i < j → δ j < δ i}

theorem measurableSet_removalRecordEvent {q : ℕ} (i : Fin q) :
    MeasurableSet (removalRecordEvent i) := by
  rw [show removalRecordEvent i = ⋂ j : {j // i < j}, {δ | δ j < δ i} by
    ext δ
    simp only [removalRecordEvent, mem_ofPred_eq, mem_iInter, Subtype.forall]]
  exact MeasurableSet.iInter fun j ↦
    measurableSet_lt (measurable_pi_apply (j : Fin q)) (measurable_pi_apply i)

/-- A position is a removal record with probability inverse to the number of entries left. -/
theorem expShiftLaw_removalRecordEvent {q : ℕ} {β : ℝ} (hβ : 0 < β) (i : Fin q) :
    (expShiftLaw (Fin q) β).real (removalRecordEvent i) = ((q - (i : ℕ) : ℕ) : ℝ)⁻¹ := by
  let s := Finset.Ici i
  let a : s := ⟨i, Finset.mem_Ici.mpr le_rfl⟩
  let f : (Fin q → ℝ) → (s → ℝ) := fun δ j ↦ δ j
  have hpre : removalRecordEvent i = f ⁻¹' strictShiftWinner (fun _ ↦ 0) 0 a := by
    ext δ
    change (∀ j, i < j → δ j < δ i) ↔
      (∀ j : s, j ≠ a → δ j - 0 + 0 < δ i - 0)
    simp only [sub_zero, add_zero]
    constructor
    · intro h j hja
      exact h j (lt_of_le_of_ne (Finset.mem_Ici.mp j.property)
        (fun he ↦ hja (Subtype.ext he.symm)))
    · intro h j hij
      let b : s := ⟨j, Finset.mem_Ici.mpr hij.le⟩
      exact h b (fun he ↦ hij.ne (congrArg Subtype.val he).symm)
  have hp : MeasurePreserving f (expShiftLaw (Fin q) β) (expShiftLaw s β) :=
    measurePreserving_restrict_expShiftLaw hβ s
  rw [hpre, hp.measureReal_preimage (measurableSet_strictShiftWinner _ _ _).nullMeasurableSet,
    expShiftLaw_strictWinner_zero_real hβ, Fintype.card_coe, Fin.card_Ici]

/-- The expected number of times the maximum is removed in a fixed order is harmonic. -/
theorem expShiftLaw_integral_removalRecords {q : ℕ} {β : ℝ} (hβ : 0 < β) :
    (∫ δ, ∑ i : Fin q, (removalRecordEvent i).indicator (fun _ ↦ (1 : ℝ)) δ
      ∂expShiftLaw (Fin q) β) = (harmonic q : ℝ) := by
  let P := expShiftLaw (Fin q) β
  let : IsProbabilityMeasure P := expShiftLaw_isProbabilityMeasure _ hβ
  change (∫ δ, ∑ i : Fin q, (removalRecordEvent i).indicator (fun _ ↦ (1 : ℝ)) δ ∂P) = _
  rw [integral_finsetSum Finset.univ
    (fun i _ ↦ (integrable_const _).indicator (measurableSet_removalRecordEvent i))]
  simp only [integral_indicator (measurableSet_removalRecordEvent _), setIntegral_const,
    smul_eq_mul, mul_one]
  change ∑ i : Fin q, (expShiftLaw (Fin q) β).real (removalRecordEvent i) = _
  simp only [expShiftLaw_removalRecordEvent hβ, harmonic, Rat.cast_sum, Rat.cast_inv,
    Rat.cast_natCast]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ ((q - j : ℕ) : ℝ)⁻¹)]
  rw [← Finset.sum_range_reflect (fun j ↦ ((j + 1 : ℕ) : ℝ)⁻¹) q]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [show q - 1 - i + 1 = q - i by have := Finset.mem_range.mp hi; omega]

end

end

end Papers.arxiv_2609_32357
