/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import TauCeti.MeasureTheory.Constructions.Pi
public import TauCeti.Probability.Distributions.Exponential.Basic
import Mathlib.Topology.Order.Lattice

/-!
# Independent exponential shifts and the top-two gap

The exponential shift law and the bound on its two largest values after deterministic offsets,
as used in §4.2 of arXiv:2609.32357v1.
-/

namespace Papers.arxiv_2609_32357

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function TauCeti TauCeti.Probability
open scoped ENNReal BigOperators

/-- The joint law of a finite family of independent rate-`β` exponential shifts. -/
@[expose] def expShiftLaw (ι : Type) [Fintype ι] (β : ℝ) : Measure (ι → ℝ) :=
  Measure.pi fun _ ↦ expMeasure β

theorem expShiftLaw_isProbabilityMeasure (ι : Type) [Fintype ι] {β : ℝ} (hβ : 0 < β) :
    IsProbabilityMeasure (expShiftLaw ι β) := by
  let : IsProbabilityMeasure (expMeasure β) := isProbabilityMeasure_expMeasure hβ
  exact inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : ι ↦ expMeasure β))

theorem expShiftLaw_ae_pos {ι : Type} [Fintype ι] {β : ℝ} (hβ : 0 < β) :
    ∀ᵐ δ ∂expShiftLaw ι β, ∀ i, 0 < δ i := by
  let : IsProbabilityMeasure (expMeasure β) := isProbabilityMeasure_expMeasure hβ
  exact ae_all_iff.mpr fun i ↦
    (measurePreserving_eval (fun _ : ι ↦ expMeasure β) i).quasiMeasurePreserving.ae
      (ae_pos_expMeasure β)

/-- Restricting the shifts to a fixed subset gives the corresponding product law. -/
theorem measurePreserving_restrict_expShiftLaw {ι : Type} [Fintype ι] {β : ℝ}
    (hβ : 0 < β) (s : Finset ι) :
    MeasurePreserving (fun δ : ι → ℝ ↦ fun i : s ↦ δ i)
      (expShiftLaw ι β) (expShiftLaw s β) := by
  let : IsProbabilityMeasure (expMeasure β) := isProbabilityMeasure_expMeasure hβ
  exact measurePreserving_pi_comp_embedding (fun _ : ι ↦ expMeasure β)
    (⟨Subtype.val, Subtype.val_injective⟩ : s ↪ ι)

/-- The top two offset scores are at most `t` apart. Membership records a maximizer and
a distinct competitor at distance at most `t`, including ties. -/
@[expose] def smallShiftGap {ι : Type} (d : ι → ℝ) (t : ℝ) : Set (ι → ℝ) :=
  {δ | ∃ i j, i ≠ j ∧ (∀ k, δ k - d k ≤ δ i - d i) ∧ δ i - d i ≤ δ j - d j + t}

theorem measurableSet_smallShiftGap {ι : Type} [Countable ι] (d : ι → ℝ) (t : ℝ) :
    MeasurableSet (smallShiftGap d t) := by
  rw [show smallShiftGap d t =
    ⋃ i, ⋃ j : {j // j ≠ i},
      (⋂ k, {δ | δ k - d k ≤ δ i - d i}) ∩ {δ | δ i - d i ≤ δ j - d j + t} by
    ext δ
    simp only [smallShiftGap, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter,
      Subtype.exists]
    constructor
    · rintro ⟨i, j, hij, hmax, hgap⟩
      exact ⟨i, j, hij.symm, hmax, hgap⟩
    · rintro ⟨i, j, hij, hmax, hgap⟩
      exact ⟨i, j, hij.symm, hmax, hgap⟩]
  exact MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦
    (MeasurableSet.iInter fun k ↦ measurableSet_le ((measurable_pi_apply k).sub_const _)
      ((measurable_pi_apply i).sub_const _)).inter
        (measurableSet_le ((measurable_pi_apply i).sub_const _)
          (((measurable_pi_apply (j : ι)).sub_const _).add_const _))

/-- The designated score exceeds every competing score by more than the given margin. -/
@[expose] def strictShiftWinner {ι : Type} (d : ι → ℝ) (t : ℝ) (i : ι) : Set (ι → ℝ) :=
  {δ | ∀ j, j ≠ i → δ j - d j + t < δ i - d i}

theorem measurableSet_strictShiftWinner {ι : Type} [Countable ι] (d : ι → ℝ)
    (t : ℝ) (i : ι) : MeasurableSet (strictShiftWinner d t i) := by
  rw [show strictShiftWinner d t i =
    ⋂ j : {j // j ≠ i}, {δ | δ j - d j + t < δ i - d i} by
      ext δ
      simp only [strictShiftWinner, mem_ofPred_eq, mem_iInter, Subtype.forall]]
  exact MeasurableSet.iInter fun j ↦
    measurableSet_lt (((measurable_pi_apply (j : ι)).sub_const _).add_const _)
      ((measurable_pi_apply i).sub_const _)

private theorem measure_Ioi_expMeasure_eq_max {β : ℝ} (hβ : 0 < β) (a : ℝ) :
    expMeasure β (Ioi a) = ENNReal.ofReal (Real.exp (-(β * max a 0))) := by
  by_cases ha : 0 ≤ a
  · simp [measure_Ioi_expMeasure hβ, ha]
  · simp [measure_Ioi_expMeasure hβ, ha, max_eq_right (le_of_not_ge ha)]

private theorem exp_tail_shift_ge {β : ℝ} (hβ : 0 < β) (a t : ℝ) (ht : 0 ≤ t) :
    ENNReal.ofReal (Real.exp (-(β * t))) * expMeasure β (Ioi a) ≤
      expMeasure β (Ioi (a + t)) := by
  simp only [measure_Ioi_expMeasure_eq_max hβ, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have hmax : max (a + t) 0 ≤ max a 0 + t :=
    max_le (by linarith [le_max_left a (0 : ℝ)]) (add_nonneg (le_max_right _ _) ht)
  nlinarith [mul_le_mul_of_nonneg_left hmax hβ.le]

private theorem strictShiftWinner_measure_ge {ι : Type} [Fintype ι] [Nontrivial ι]
    {β : ℝ} (hβ : 0 < β) (d : ι → ℝ) (t : ℝ) (ht : 0 ≤ t) (i : ι) :
    ENNReal.ofReal (Real.exp (-(β * t))) * expShiftLaw ι β (strictShiftWinner d 0 i) ≤
      expShiftLaw ι β (strictShiftWinner d t i) := by
  classical
  let : IsProbabilityMeasure (expMeasure β) := isProbabilityMeasure_expMeasure hβ
  let ι' := {j // j ≠ i}
  let : IsProbabilityMeasure (expShiftLaw ι' β) := expShiftLaw_isProbabilityMeasure _ hβ
  have hne : (Finset.univ : Finset ι').Nonempty := by
    obtain ⟨j, hj⟩ := exists_ne i
    exact ⟨⟨j, hj⟩, Finset.mem_univ _⟩
  let b : (ι' → ℝ) → ℝ := fun z ↦ Finset.univ.sup' hne fun j ↦ z j - d j + d i
  have hb : Measurable b :=
    (Continuous.finset_sup'_apply _ fun j _ ↦ ((continuous_apply j).sub continuous_const).add
      continuous_const).measurable
  let split := Equiv.funSplitAt i ℝ
  have hsplit : MeasurePreserving split (expShiftLaw ι β)
      ((expMeasure β).prod (expShiftLaw ι' β)) :=
    measurePreserving_piSplitAt (fun _ : ι ↦ expMeasure β) i
  have hFubini (s : ℝ) : expShiftLaw ι β (strictShiftWinner d s i) =
      ∫⁻ z, expMeasure β (Ioi (b z + s)) ∂expShiftLaw ι' β := by
    let E : Set (ℝ × (ι' → ℝ)) := {p | b p.2 + s < p.1}
    have hE : MeasurableSet E :=
      measurableSet_lt ((hb.comp measurable_snd).add_const _) measurable_fst
    have hpre : split ⁻¹' E = strictShiftWinner d s i := by
      ext δ
      change b (fun j : ι' ↦ δ j) + s < δ i ↔ ∀ j, j ≠ i → δ j - d j + s < δ i - d i
      constructor
      · intro h j hj
        have hterm := Finset.le_sup' (f := fun k : ι' ↦ δ k - d k + d i)
          (Finset.mem_univ (⟨j, hj⟩ : ι'))
        change δ j - d j + d i ≤ b (fun j : ι' ↦ δ j) at hterm
        linarith
      · intro h
        obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' hne
          (fun k : ι' ↦ δ k - d k + d i)
        have hj' := h (j : ι) j.property
        change b (fun j : ι' ↦ δ j) = δ j - d j + d i at hj
        linarith
    rw [← hpre, hsplit.measure_preimage hE.nullMeasurableSet, Measure.prod_apply_symm hE]
    rfl
  rw [hFubini 0, hFubini t, ← lintegral_const_mul']
  · apply lintegral_mono
    intro z
    simpa only [add_zero] using exp_tail_shift_ge hβ (b z) t ht
  · simp

private theorem expShiftLaw_shift_ne_ae {ι : Type} [Fintype ι]
    {β : ℝ} (hβ : 0 < β) (d : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    ∀ᵐ δ ∂expShiftLaw ι β, δ i - d i ≠ δ j - d j := by
  let : IsProbabilityMeasure (expMeasure β) := isProbabilityMeasure_expMeasure hβ
  let E : Set (ℝ × ℝ) := {p | p.1 - d i = p.2 - d j}
  have hE : MeasurableSet E :=
    measurableSet_eq_fun (measurable_fst.sub_const _) (measurable_snd.sub_const _)
  have hpres : MeasurePreserving (fun δ : ι → ℝ ↦ (δ i, δ j)) (expShiftLaw ι β)
      ((expMeasure β).prod (expMeasure β)) :=
    measurePreserving_eval_pair (fun _ : ι ↦ expMeasure β) hij
  have hzero : (expMeasure β).prod (expMeasure β) E = 0 := by
    rw [Measure.prod_apply_symm hE]
    have hsection (y : ℝ) : (fun x : ℝ ↦ (x, y)) ⁻¹' E = {y - d j + d i} := by
      ext x
      change x - d i = y - d j ↔ x = y - d j + d i
      constructor <;> intro h <;> linarith
    simp_rw [hsection, measure_singleton, lintegral_zero]
  apply ae_iff.mpr
  have heq : {δ : ι → ℝ | ¬ δ i - d i ≠ δ j - d j} =
      (fun δ : ι → ℝ ↦ (δ i, δ j)) ⁻¹' E := by
    ext δ
    exact not_not
  rw [heq, hpres.measure_preimage hE.nullMeasurableSet, hzero]

theorem measure_iUnion_strictShiftWinner {ι : Type} [Fintype ι] (d : ι → ℝ)
    (t : ℝ) (ht : 0 ≤ t) (β : ℝ) :
    expShiftLaw ι β (⋃ i, strictShiftWinner d t i) =
      ∑ i, expShiftLaw ι β (strictShiftWinner d t i) := by
  rw [measure_iUnion ?_ (measurableSet_strictShiftWinner d t), tsum_fintype]
  intro i j hij
  refine disjoint_left.mpr fun δ hi hj ↦ ?_
  have hij' := hi j hij.symm
  have hji' := hj i hij
  linarith

theorem measure_strictShiftWinner_zero {ι : Type} [Fintype ι] [Nonempty ι]
    {β : ℝ} (hβ : 0 < β) (d : ι → ℝ) :
    expShiftLaw ι β (⋃ i, strictShiftWinner d 0 i) = 1 := by
  let : IsProbabilityMeasure (expShiftLaw ι β) := expShiftLaw_isProbabilityMeasure ι hβ
  have hae : ∀ᵐ δ ∂expShiftLaw ι β, ∀ i j, i ≠ j → δ i - d i ≠ δ j - d j := by
    refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ hn ↦ (hn h).elim
    · exact (expShiftLaw_shift_ne_ae hβ d h).mono fun _ hd _ ↦ hd
  apply (prob_compl_eq_zero_iff (MeasurableSet.iUnion (measurableSet_strictShiftWinner d 0))).mp
  apply ae_iff.mp
  filter_upwards [hae] with δ hδ
  have hne : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne (fun k : ι ↦ δ k - d k)
  refine mem_iUnion.mpr ⟨i, fun j hji ↦ ?_⟩
  have hle := Finset.le_sup' (f := fun k : ι ↦ δ k - d k) (Finset.mem_univ j)
  rw [hi] at hle
  simpa only [add_zero] using lt_of_le_of_ne hle (hδ j i hji)

/-- The gap bound of §4.2. Shifts may have arbitrary real offsets. -/
theorem expShiftLaw_smallShiftGap_le {ι : Type} [Fintype ι]
    (hq : 2 ≤ Fintype.card ι) {β : ℝ} (hβ : 0 < β) (d : ι → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    (expShiftLaw ι β).real (smallShiftGap d t) ≤ 1 - Real.exp (-(β * t)) := by
  let : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp hq
  let : IsProbabilityMeasure (expShiftLaw ι β) := expShiftLaw_isProbabilityMeasure ι hβ
  let U := ⋃ i, strictShiftWinner d t i
  have hm : MeasurableSet U := MeasurableSet.iUnion (measurableSet_strictShiftWinner d t)
  have hsub : smallShiftGap d t ⊆ Uᶜ := by
    rintro δ ⟨i, j, hij, hmax, hgap⟩ hδ
    obtain ⟨k, hk⟩ := mem_iUnion.mp hδ
    by_cases hki : k = i
    · subst k
      have hstrict := hk j hij.symm
      linarith
    · have hstrict := hk i (fun h ↦ hki h.symm)
      linarith [hmax k]
  have hlarge : ENNReal.ofReal (Real.exp (-(β * t))) ≤ expShiftLaw ι β U := calc
    _ = ENNReal.ofReal (Real.exp (-(β * t))) *
        expShiftLaw ι β (⋃ i, strictShiftWinner d 0 i) := by
          rw [measure_strictShiftWinner_zero hβ, mul_one]
    _ ≤ expShiftLaw ι β U := by
      rw [measure_iUnion_strictShiftWinner d 0 (le_refl _) β,
        show U = ⋃ i, strictShiftWinner d t i from rfl,
        measure_iUnion_strictShiftWinner d t ht β, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ strictShiftWinner_measure_ge hβ d t ht i
  have hlargeReal := ENNReal.toReal_mono (measure_ne_top (expShiftLaw ι β) U) hlarge
  rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), ← measureReal_def] at hlargeReal
  calc
    _ ≤ (expShiftLaw ι β).real Uᶜ := measureReal_mono hsub
    _ = 1 - (expShiftLaw ι β).real U := probReal_compl_eq_one_sub hm
    _ ≤ _ := sub_le_sub_left hlargeReal _

/-- The form of the shifted-gap bound used for clauses and edges, linear in the rate. -/
theorem expShiftLaw_smallShiftGap_le_mul {ι : Type} [Fintype ι]
    (hq : 2 ≤ Fintype.card ι) {β : ℝ} (hβ : 0 < β) (d : ι → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    (expShiftLaw ι β).real (smallShiftGap d t) ≤ β * t :=
  (expShiftLaw_smallShiftGap_le hq hβ d t ht).trans (by
    linarith [Real.add_one_le_exp (-(β * t))])

end

end

end Papers.arxiv_2609_32357
