/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CompactInverseNet
public import Papers.arxiv_2612_50207.TracePenaltyBounds
public import Papers.arxiv_2612_50207.UniformRidgeGap
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-! # Uniform invertibility of the known-means trace correction in Appendix B.1 -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Matrix.Norms.L2Operator NNReal Topology

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

private theorem prob_inter_tendsto_one (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (U V : ∀ n, Set (Ω n)) (hm : ∀ n, NullMeasurableSet (V n) (P n))
    (hU : Tendsto (fun n ↦ (P n).real (U n)) atTop (𝓝 1))
    (hV : Tendsto (fun n ↦ (P n).real (V n)) atTop (𝓝 1)) :
    Tendsto (fun n ↦ (P n).real (U n ∩ V n)) atTop (𝓝 1) := by
  have hl : Tendsto (fun n ↦ (P n).real (U n) - (1-(P n).real (V n))) atTop (𝓝 1) := by
    simpa using hU.sub ((tendsto_const_nhds (x := (1:ℝ))).sub hV)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds _ (fun _ ↦ measureReal_le_one)
  intro n
  have hs : U n ⊆ (U n ∩ V n) ∪ (V n)ᶜ := by
    intro ω h
    by_cases hv : ω ∈ V n
    · exact Or.inl ⟨h,hv⟩
    · exact Or.inr hv
  have h := (measureReal_mono (μ := P n) hs).trans (measureReal_union_le _ _)
  rw [probReal_compl_eq_one_sub₀ (hm n)] at h
  linarith only [h]

private theorem prob_finset_tendsto_one {ι : Type*} (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (U : ι → ∀ n, Set (Ω n)) (F : Finset ι)
    (hm : ∀ i ∈ F, ∀ n, NullMeasurableSet (U i n) (P n))
    (hu : ∀ i ∈ F, Tendsto (fun n ↦ (P n).real (U i n)) atTop (𝓝 1)) :
    Tendsto (fun n ↦ (P n).real {ω | ∀ i ∈ F, ω ∈ U i n}) atTop (𝓝 1) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert i F hi ih =>
    have hf := ih (fun j hj ↦ hm j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hu j (Finset.mem_insert_of_mem hj))
    have h := prob_inter_tendsto_one P (fun n ↦ {ω | ∀ j ∈ F, ω ∈ U j n}) (U i)
      (hm i (Finset.mem_insert_self _ _)) hf (hu i (Finset.mem_insert_self _ _))
    simpa only [Finset.forall_mem_insert, ofPred_and, ofPred_mem_eq, inter_comm (U i _)] using h

variable {pDim qDim : ℕ → ℕ}
local notation "Idx" n => Fin (pDim n) ⊕ Fin (qDim n)
local notation "design" r => viewData (observationColumns r) id

/-- The uniform gap, Gram norm bound, and bounds for the inverse correction all hold
on a common sequence of events whose probabilities tend to one. -/
theorem gaussian_traceCorrection_uniform_controls (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Idx n))
    (S : ∀ n, Matrix (Idx n) (Idx n) ℝ) (hS : ∀ n, (S n).PosSemidef)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hlaw : ∀ n i, HasLaw (R n i) (multivariateGaussian 0 (S n)) (P n))
    (dim : ∀ n, 2 ≤ Fintype.card (Idx n)) (K : Set (ℝ × ℝ)) (hK : IsCompact K)
    {σ ℓ L g D : ℝ} (hk : ∀ z ∈ K, z.1 ∈ Icc ℓ L ∧ z.2 ∈ Icc ℓ L)
    (hℓ : 0 < ℓ) (hσ : 0 < σ) (hM : ∀ n, ‖S n‖ ≤ σ^2) (hg : 0 < g) (hD : 0 ≤ D)
    (hd : ∀ᶠ n in atTop, (Fintype.card (Idx n) : ℝ) ≤ D*n)
    (hgap : Tendsto (fun n ↦ (P n).real {ω | ∀ z ∈ K, g ≤ leadingRidgeGap (dim n) z.1 z.2
      (empiricalGram (rowData (R n) ω))}) atTop (𝓝 1)) :
    ∃ B C : ℝ, 0 < B ∧ 0 ≤ C ∧ ∃ E : ∀ n, Set (Ω n),
      (∀ n, NullMeasurableSet (E n) (P n)) ∧
      Tendsto (fun n ↦ (P n).real (E n)) atTop (𝓝 1) ∧
      ∀ n ω, ω ∈ E n →
        let T := fun z : ℝ × ℝ ↦ traceCorrectionMatrix (dim n) z.1 z.2 (rowData (R n) ω)
        ‖empiricalGram (rowData (R n) ω)‖ ≤ (gaussianDesignBound D (σ^2))^2 ∧
        (∀ z ∈ K, g ≤ leadingRidgeGap (dim n) z.1 z.2 (empiricalGram (rowData (R n) ω))) ∧
        (∀ z ∈ K, IsUnit (T z) ∧ ‖(T z)⁻¹‖ ≤ B) ∧
        LipschitzOnWith C.toNNReal (fun z ↦ (T z)⁻¹) K := by
  classical
  let M₀ := (gaussianDesignBound D (σ^2))^2
  let c := g*ℓ/(16*(M₀+L))
  let b := 2*(1+2/c)
  let e := 4*(1+2/c)^2*(16*√8/g)
  let B := max 1 b
  let A := traceFactorLipschitzBound D M₀ ℓ g
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hA : 0 ≤ A := traceFactorLipschitzBound_nonneg hD (sq_nonneg _) hℓ hg
  obtain ⟨F, hFK, hnet⟩ := exists_finset_uniform_inverse K hK hA hB
  let r n (ω : Ω n) := fun i ↦ R n i ω
  let G n (ω : Ω n) := empiricalGram (rowData (R n) ω)
  let Gap n := {ω : Ω n | ∀ z ∈ K, g ≤ leadingRidgeGap (dim n) z.1 z.2 (G n ω)}
  let Small n := {ω : Ω n | ‖G n ω‖ ≤ M₀}
  let Point (z : ℝ × ℝ) n := {ω : Ω n | traceCorrectionBounds (dim n) z.1 z.2 b
    (e*√(log n/n)) (r n ω)}
  let Net n := {ω : Ω n | ∀ z ∈ F, ω ∈ Point z n}
  have hr (n : ℕ) : AEMeasurable (r n) (P n) := .of_eval fun i ↦ (hlaw n i).aemeasurable
  have hmGap (n : ℕ) : NullMeasurableSet (Gap n) (P n) :=
    (hr n).nullMeasurableSet_preimage (measurableSet_uniform_sampleRidgeGap (dim n) K hℓ
      (fun z hz ↦ ⟨(hk z hz).1.1,(hk z hz).2.1⟩) g)
  have hmSmall (n : ℕ) : NullMeasurableSet (Small n) (P n) := by
    have hm : Measurable (fun v : Fin n → EuclideanSpace ℝ (Idx n) ↦ empiricalGram (design v)) := by
      apply measurable_jointGram.comp
      unfold observationColumns
      fun_prop
    exact (hr n).nullMeasurableSet_preimage (measurableSet_le hm.norm measurable_const)
  have hmPoint (z : ℝ × ℝ) (n : ℕ) : NullMeasurableSet (Point z n) (P n) :=
    (hr n).nullMeasurableSet_preimage (measurableSet_traceCorrectionBounds (dim n) z.1 z.2 _ _)
  have hmNet (n : ℕ) : NullMeasurableSet (Net n) (P n) := by
    have heq : Net n = ⋂ z : ↥F, Point z.val n := by ext ω; simp [Net]
    rw [heq]
    exact .iInter fun z ↦ hmPoint z.val n
  have hnetProb : Tendsto (fun n ↦ (P n).real (Net n)) atTop (𝓝 1) := by
    apply prob_finset_tendsto_one P Point F (fun z _ ↦ hmPoint z)
    intro z hz
    have hzK := hFK hz
    have hzGap : Tendsto (fun n ↦ (P n).real {ω | g ≤ leadingRidgeGap (dim n) z.1 z.2 (G n ω)})
        atTop (𝓝 1) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le hgap tendsto_const_nhds
      · exact fun _ ↦ measureReal_mono (fun _ hω ↦ hω z hzK)
      · exact fun _ ↦ measureReal_le_one
    exact (gaussian_traceCorrectionBounds_explicit P R S hS hi hlaw dim (fun _ ↦ z.1)
      (fun _ ↦ z.2) (fun _ ↦ (hk z hzK).1) (fun _ ↦ (hk z hzK).2) hℓ hσ hM hg hD hd hzGap).2.2
  have hsmallProb : Tendsto (fun n ↦ (P n).real (Small n)) atTop (𝓝 1) := by
    have hl : Tendsto (fun n : ℕ ↦ 1 - exp (-(n : ℝ))) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
        (tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds _ (.of_forall fun _ ↦ measureReal_le_one)
    filter_upwards [hd, eventually_gt_atTop (0 : ℕ)] with n hdn hn
    have htail : (P n).real (Small n)ᶜ ≤ exp (-(n:ℝ)) := by
      apply (measureReal_mono ?_).trans (gaussian_sampleCovariance_tail (hS n) hn (R n)
        (hi n) (hlaw n) hD hdn (hM n))
      exact fun _ hω ↦ Or.inl (lt_of_not_ge hω)
    rw [probReal_compl_eq_one_sub₀ (hmSmall n)] at htail
    linarith only [htail]
  let Eligible (n : ℕ) : Prop := ((pDim n : ℝ) + qDim n)/n ≤ D
  have hel : ∀ᶠ n in atTop, Eligible n := by
    filter_upwards [hd, eventually_gt_atTop (0 : ℕ)] with n hdn hn
    apply (div_le_iff₀ (Nat.cast_pos.mpr hn : 0 < (n:ℝ))).2
    simpa using hdn
  let E (n : ℕ) : Set (Ω n) := if Eligible n then (Gap n ∩ Small n) ∩ Net n else ∅
  refine ⟨2*B, (2*B)^2*A, by positivity, mul_nonneg (sq_nonneg _) hA, E, ?_, ?_, ?_⟩
  · intro n
    by_cases hn : Eligible n
    · simpa only [E, ite_eq_left hn] using ((hmGap n).inter (hmSmall n)).inter (hmNet n)
    · simp [E, hn]
  · have hgood := prob_inter_tendsto_one P _ Net hmNet
      (prob_inter_tendsto_one P Gap Small hmSmall hgap hsmallProb) hnetProb
    apply hgood.congr'
    filter_upwards [hel] with n hn
    simp only [E, ite_eq_left hn]
  · intro n ω he
    by_cases hn : Eligible n
    · have hh : ω ∈ (Gap n ∩ Small n) ∩ Net n := by simpa only [E, ite_eq_left hn] using he
      let T (z : ℝ × ℝ) := ridgeTraceFactor n (G n ω) (dim n) z.1 z.2
      have hL : LipschitzOnWith A.toNNReal T K := ridgeTraceFactor_lipschitzOnWith n (G n ω)
        (empiricalGram_posSemidef _) (dim n) hn hh.1.2 hg hℓ K
        (fun z hz ↦ ⟨(hk z hz).1.1,(hk z hz).2.1,hh.1.1 z hz⟩)
      refine ⟨hh.1.2, hh.1.1, ?_⟩
      apply hnet T hL
      intro z hz
      have hpoint := hh.2 z hz
      exact ⟨hpoint.1, hpoint.2.1.trans (le_max_right _ _)⟩
    · simp [E, hn] at he

/-- On events of probability tending to one the ordinary trace factor is invertible
throughout the compact search set. Its inverse A₀ is bounded and Lipschitz there
with deterministic constants. All three conclusions use the same event and constants. -/
theorem gaussian_traceCorrection_uniform_inverse (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Idx n))
    (S : ∀ n, Matrix (Idx n) (Idx n) ℝ) (hS : ∀ n, (S n).PosSemidef)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hlaw : ∀ n i, HasLaw (R n i) (multivariateGaussian 0 (S n)) (P n))
    (dim : ∀ n, 2 ≤ Fintype.card (Idx n)) (K : Set (ℝ × ℝ)) (hK : IsCompact K)
    {σ ℓ L g D : ℝ} (hk : ∀ z ∈ K, z.1 ∈ Icc ℓ L ∧ z.2 ∈ Icc ℓ L)
    (hℓ : 0 < ℓ) (hσ : 0 < σ) (hM : ∀ n, ‖S n‖ ≤ σ^2) (hg : 0 < g) (hD : 0 ≤ D)
    (hd : ∀ᶠ n in atTop, (Fintype.card (Idx n) : ℝ) ≤ D*n)
    (hgap : Tendsto (fun n ↦ (P n).real {ω | ∀ z ∈ K, g ≤ leadingRidgeGap (dim n) z.1 z.2
      (empiricalGram (rowData (R n) ω))}) atTop (𝓝 1)) :
    ∃ B C : ℝ, 0 < B ∧ 0 ≤ C ∧ ∃ E : ∀ n, Set (Ω n),
      (∀ n, NullMeasurableSet (E n) (P n)) ∧
      Tendsto (fun n ↦ (P n).real (E n)) atTop (𝓝 1) ∧
      ∀ n ω, ω ∈ E n →
        let T := fun z : ℝ × ℝ ↦ traceCorrectionMatrix (dim n) z.1 z.2 (rowData (R n) ω)
        (∀ z ∈ K, IsUnit (T z) ∧ ‖(T z)⁻¹‖ ≤ B) ∧
        LipschitzOnWith C.toNNReal (fun z ↦ (T z)⁻¹) K := by
  obtain ⟨B, C, hB, hC, E, hm, hp, hE⟩ := gaussian_traceCorrection_uniform_controls P R S hS hi
    hlaw dim K hK hk hℓ hσ hM hg hD hd hgap
  exact ⟨B, C, hB, hC, E, hm, hp, fun n ω he ↦ (hE n ω he).2.2⟩

end Papers.arxiv_2612_50207
