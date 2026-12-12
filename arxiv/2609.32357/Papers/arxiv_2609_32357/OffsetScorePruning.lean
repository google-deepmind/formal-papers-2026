/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.OffsetScores
import Mathlib.Tactic

/-!
# Harmonic potential for deleting feasible roots

The probability that removing a set of feasible roots changes the output bit is bounded by the
drop in the expected harmonic potential of the positive roots, as used in §4.2.2.
-/

namespace Papers.arxiv_2609_32357

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function TauCeti
open scoped BigOperators ENNReal

variable {ι : Type}

private theorem iUnion_positiveShiftPattern [Finite ι] (d : ι → ℝ) :
    (⋃ A, positiveShiftPattern d A) = univ := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  refine subset_antisymm (subset_univ _) fun δ _ ↦ ?_
  refine mem_iUnion.mpr ⟨Finset.univ.filter (fun i ↦ 0 < δ i - d i), ?_⟩
  exact (mem_positiveShiftPattern d _ δ).mpr fun i ↦ by simp

private theorem pairwise_disjoint_positiveShiftPattern (d : ι → ℝ) :
    Pairwise (Disjoint on positiveShiftPattern d) := by
  intro A B hne
  apply disjoint_left.mpr
  intro δ hA hB
  apply hne
  ext i
  exact ((mem_positiveShiftPattern d A δ).mp hA i).symm.trans
    ((mem_positiveShiftPattern d B δ).mp hB i)

variable [Fintype ι]

/-- The exact positivity-pattern probabilities sum to one. -/
theorem expShiftLaw_positivePattern_weights {β : ℝ} (hβ : 0 < β) (d : ι → ℝ) :
    ∑ A : Finset ι, (expShiftLaw ι β).real (positiveShiftPattern d A) = 1 := by
  let : IsProbabilityMeasure (expShiftLaw ι β) := expShiftLaw_isProbabilityMeasure _ hβ
  rw [← measureReal_iUnion_fintype (pairwise_disjoint_positiveShiftPattern d)
    (measurableSet_positiveShiftPattern d), iUnion_positiveShiftPattern, probReal_univ]

private theorem measureReal_le_sum_pattern_pieces (μ : Measure (ι → ℝ))
    (d : ι → ℝ) (E : Set (ι → ℝ)) :
    μ.real E ≤ ∑ A : Finset ι, μ.real (positiveShiftPattern d A ∩ E) := by
  have heq : (⋃ A, positiveShiftPattern d A ∩ E) = E := by
    rw [← iUnion_inter, iUnion_positiveShiftPattern, univ_inter]
  calc
    _ = μ.real (⋃ A, positiveShiftPattern d A ∩ E) := congrArg (fun X ↦ μ.real X) heq.symm
    _ ≤ _ := measureReal_iUnion_fintype_le _

variable [DecidableEq ι]

private theorem cond_pruning_probability_le {β : ℝ} (hβ : 0 < β) (d : ι → ℝ)
    (hd : ∀ i, 0 ≤ d i) (tag : ι → Bool) {S T : Finset ι} (hTS : T ⊆ S)
    (hanchor : ∃ a ∈ T, d a = 0) (A : Finset ι)
    (hpos : expShiftLaw ι β (positiveShiftPattern d A) ≠ 0) :
    (cond (expShiftLaw ι β) (positiveShiftPattern d A)).real
        {δ | offsetTagAssignment S d tag δ ≠ offsetTagAssignment T d tag δ} ≤
      (((A ∩ S).card - (A ∩ T).card : ℕ) : ℝ) / (A ∩ S).card := by
  classical
  let μ := expShiftLaw ι β
  let ν := cond μ (positiveShiftPattern d A)
  let : IsProbabilityMeasure (expMeasure β) := isProbabilityMeasure_expMeasure hβ
  let : IsProbabilityMeasure μ := expShiftLaw_isProbabilityMeasure _ hβ
  let : IsProbabilityMeasure ν := cond_isProbabilityMeasure hpos
  let B := A ∩ S
  let C := B \ T
  obtain ⟨a, haT, hda⟩ := hanchor
  have hpat : ∀ᵐ δ ∂ν, δ ∈ positiveShiftPattern d A :=
    ae_cond_mem (measurableSet_positiveShiftPattern d A)
  have habs : ν ≪ μ := cond_absolutelyContinuous
  have hposAnchor : ∀ᵐ δ ∂ν, 0 < δ a :=
    habs.ae_le ((expShiftLaw_ae_pos hβ).mono fun _ h ↦ h a)
  obtain ⟨δ, hδA, hδa⟩ := (hpat.and hposAnchor).exists
  have haA : a ∈ A := ((mem_positiveShiftPattern d A δ).mp hδA a).mp
    (by simpa only [hda, sub_zero] using hδa)
  let : Nonempty B := ⟨⟨a, Finset.mem_inter.mpr ⟨haA, hTS haT⟩⟩⟩
  let f : (ι → ℝ) → (B → ℝ) := fun δ (i : B) ↦ δ i - d i
  let e : B ↪ A := ⟨fun i ↦ ⟨i, (Finset.mem_inter.mp i.property).1⟩,
    fun _ _ h ↦ Subtype.ext (congrArg (fun z : A ↦ (z : ι)) h)⟩
  have hpA : MeasurePreserving (fun δ (i : A) ↦ δ i - d i) ν (expShiftLaw A β) :=
    ⟨measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (i : ι)).sub_const _,
      expShiftLaw_positiveScores_cond hβ d hd A hpos⟩
  have hp : MeasurePreserving f ν (expShiftLaw B β) :=
    (measurePreserving_pi_comp_embedding (fun _ : A ↦ expMeasure β) e).comp hpA
  let j : C ↪ B := ⟨fun i ↦ ⟨i, (Finset.mem_sdiff.mp i.property).1⟩,
    fun _ _ h ↦ Subtype.ext (congrArg (fun z : B ↦ (z : ι)) h)⟩
  let W := ⋃ i : C, strictShiftWinner (fun _ : B ↦ 0) 0 (j i)
  let U := ⋃ i : B, strictShiftWinner (fun _ : B ↦ 0) 0 i
  let : IsProbabilityMeasure (expShiftLaw B β) := expShiftLaw_isProbabilityMeasure _ hβ
  have hwin : ∀ᵐ z ∂expShiftLaw B β, z ∈ U := by
    apply (ae_mem_iff_measure_eq (MeasurableSet.iUnion
      (measurableSet_strictShiftWinner _ 0)).nullMeasurableSet).mpr
    rw [measure_strictShiftWinner_zero hβ, measure_univ]
  have hsub : ∀ᵐ δ ∂ν,
      δ ∈ {δ | offsetTagAssignment S d tag δ ≠ offsetTagAssignment T d tag δ} →
        δ ∈ f ⁻¹' W := by
    filter_upwards [hpat, hp.quasiMeasurePreserving.ae hwin] with δ hδA hwinδ
    intro hchange
    obtain ⟨i, hi⟩ := mem_iUnion.mp hwinδ
    have hiS := (Finset.mem_inter.mp i.property).2
    have hscores := (mem_positiveShiftPattern d A δ).mp hδA
    have hstrict (k : ι) (hkS : k ∈ S) (hki : k ≠ (i : ι)) :
        δ k - d k < δ i - d i := by
      by_cases hkA : k ∈ A
      · let kB : B := ⟨k, Finset.mem_inter.mpr ⟨hkA, hkS⟩⟩
        have hkne : kB ≠ i := fun h ↦ hki (congrArg Subtype.val h)
        have ht := hi kB hkne
        simpa only [sub_zero, add_zero] using ht
      · exact (le_of_not_gt (fun h ↦ hkA ((hscores k).mp h))).trans_lt
          ((hscores i).mpr (Finset.mem_inter.mp i.property).1)
    have hiT : (i : ι) ∉ T := by
      intro hiT
      exact hchange ((offsetTagAssignment_eq_tag_of_strict_max hiS hstrict).trans
        (offsetTagAssignment_eq_tag_of_strict_max hiT
          (fun k hkT ↦ hstrict k (hTS hkT))).symm)
    exact mem_iUnion.mpr ⟨⟨i, Finset.mem_sdiff.mpr ⟨i.property, hiT⟩⟩, hi⟩
  have hW : MeasurableSet W := MeasurableSet.iUnion fun i ↦ measurableSet_strictShiftWinner _ _ _
  have hC : C.card = B.card - (A ∩ T).card := by
    have heq : C = B \ (A ∩ T) := by
      ext i
      simp only [C, B, Finset.mem_sdiff, Finset.mem_inter]
      tauto
    rw [heq, Finset.card_sdiff_of_subset]
    exact fun i hi ↦ Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hi).1,
      hTS (Finset.mem_inter.mp hi).2⟩
  change ν.real _ ≤ _
  calc
    _ ≤ ν.real (f ⁻¹' W) :=
      ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono_ae hsub)
    _ = (expShiftLaw B β).real W := hp.measureReal_preimage hW.nullMeasurableSet
    _ ≤ ∑ i : C, (expShiftLaw B β).real (strictShiftWinner (fun _ : B ↦ 0) 0 (j i)) :=
      measureReal_iUnion_fintype_le _
    _ = _ := by
      simp only [expShiftLaw_strictWinner_zero_real hβ, Finset.sum_const, Finset.card_univ,
        Fintype.card_coe, nsmul_eq_mul, hC, B, div_eq_mul_inv]

/-- Under independent exponential shifts, removing candidates changes the chosen polarity
with probability at most the drop in positive-root harmonic potential. -/
theorem offsetTagAssignment_changeProb_le {β : ℝ} (hβ : 0 < β) (d : ι → ℝ)
    (hd : ∀ i, 0 ≤ d i) (tag : ι → Bool) {S T : Finset ι} (hTS : T ⊆ S)
    (hanchor : ∃ a ∈ T, d a = 0) :
    (expShiftLaw ι β).real {δ | offsetTagAssignment S d tag δ ≠ offsetTagAssignment T d tag δ} ≤
      positiveRootHarmonic β d S - positiveRootHarmonic β d T := by
  classical
  let μ := expShiftLaw ι β
  let : IsProbabilityMeasure μ := expShiftLaw_isProbabilityMeasure _ hβ
  let E := {δ | offsetTagAssignment S d tag δ ≠ offsetTagAssignment T d tag δ}
  unfold positiveRootHarmonic
  rw [← Finset.sum_sub_distrib]
  apply (measureReal_le_sum_pattern_pieces μ d E).trans
  refine Finset.sum_le_sum fun A _ ↦ ?_
  rw [← mul_sub]
  let P := positiveShiftPattern d A
  have hP : MeasurableSet P := measurableSet_positiveShiftPattern d A
  have hpiece : μ.real (P ∩ E) = μ.real P * (cond μ P).real E := by
    have he := cond_mul_eq_inter hP E μ
    simp only [measureReal_def, ← he, ENNReal.toReal_mul, mul_comm]
  rw [hpiece]
  by_cases hpos : μ P = 0
  · change μ.real P * (cond μ P).real E ≤ μ.real P * _
    simp only [measureReal_def, hpos, ENNReal.toReal_zero, zero_mul, le_refl]
  · apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
    have hc : (A ∩ T).card ≤ (A ∩ S).card :=
      Finset.card_le_card (fun i hi ↦ Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hi).1,
        hTS (Finset.mem_inter.mp hi).2⟩)
    exact (cond_pruning_probability_le hβ d hd tag hTS hanchor A hpos).trans
      (cardinal_ratio_le_harmonic_sub hc)

/-- The potential of a candidate set is bounded by the harmonic number of its size. -/
theorem positiveRootHarmonic_le_harmonic_card {β : ℝ} (hβ : 0 < β)
    (d : ι → ℝ) (S : Finset ι) : positiveRootHarmonic β d S ≤ (harmonic S.card : ℝ) := by
  unfold positiveRootHarmonic
  calc
    _ ≤ ∑ A : Finset ι, (expShiftLaw ι β).real (positiveShiftPattern d A) *
        (harmonic S.card : ℝ) := by
      refine Finset.sum_le_sum fun A _ ↦ mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
      have h := cardinal_ratio_le_harmonic_sub (Finset.card_le_card Finset.inter_subset_right :
        (A ∩ S).card ≤ S.card)
      exact sub_nonneg.mp ((div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans h)
    _ = _ := by rw [← Finset.sum_mul, expShiftLaw_positivePattern_weights hβ d, one_mul]

end

end

end Papers.arxiv_2609_32357
