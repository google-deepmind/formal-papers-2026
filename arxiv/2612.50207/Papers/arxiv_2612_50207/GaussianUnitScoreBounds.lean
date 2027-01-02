/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.UnitScoreEntries
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic

/-! # A joint probability bound for the unit score moments and their total energy -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open MeasureTheory ProbabilityTheory Matrix WithLp Real Filter Set
open scoped Topology Matrix.Norms.L2Operator

variable {p q n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
local notation "I" => Fin p ⊕ Fin q
local notation "E" => EuclideanSpace ℝ I
local notation "N" => Fintype.card I

private theorem abs_matrix_entry_le (A : Matrix (Fin 2) (Fin 2) ℝ) (k l : Fin 2) :
    |A k l| ≤ ‖A‖ := by
  let e := EuclideanSpace.single l (1 : ℝ)
  let z := toLp 2 (A *ᵥ ofLp e)
  have h₁ : |z k| ≤ ‖z‖ := PiLp.norm_apply_le z k
  have h₂ : ‖z‖ ≤ ‖A‖ * ‖e‖ := A.l2_opNorm_mulVec e
  simpa [e, z, EuclideanSpace.single, PiLp.ofLp_single, PiLp.norm_single] using h₁.trans h₂

/-- Each full-fit population entry for the unit blocks is bounded by the covariance norm. -/
theorem abs_fullUnitEntry_le (S : Matrix I I ℝ) (hS : S.PosSemidef)
    (dim : 2 ≤ N) (x y : ℝ) (r : Fin n → E) (k l : Fin 2) :
    |fullUnitEntry S dim x y r k l| ≤ ‖S‖ := by
  let w := fullScoreDirection dim x y 0 r
  have hw : ‖w.1‖ ≤ 1 ∧ ‖w.2‖ ≤ 1 :=
    blockScoreDirection_norm_le_one 0 _ (by simp) (by simp)
  have hv : max (‖w.1‖ ^ 2) (‖w.2‖ ^ 2) ≤ 1 := by
    apply max_le <;> nlinarith [hw.1, hw.2, norm_nonneg w.1, norm_nonneg w.2]
  have hs : S.toBlocks₂₁ = S.toBlocks₁₂ᵀ := by
    ext i j
    exact (hS.isHermitian.apply (Sum.inr i) (Sum.inl j)).symm
  have h := scoreCovariance_opNorm_le S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₂ (ofLp w.1) (ofLp w.2)
  rw [← hs, fromBlocks_toBlocks] at h
  have hbound := mul_le_mul_of_nonneg_left hv (norm_nonneg S)
  rw [mul_one] at hbound
  exact (abs_matrix_entry_le _ k l).trans (h.trans hbound)

private theorem abs_score_le {a : EuclideanSpace ℝ (Fin p)} {b : EuclideanSpace ℝ (Fin q)}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (k l : Fin 2) (z : E) :
    |scoreMomentEntry a b k l z| ≤ ‖z‖^2 := by
  let A := scoreMap (ofLp a) (ofLp b)
  have hs : ‖A‖^2 ≤ 1 := by
    rw [scoreMap_opNorm_sq]
    apply max_le <;> nlinarith [norm_nonneg a, norm_nonneg b]
  have hn : ‖A‖ ≤ 1 := by nlinarith [norm_nonneg A]
  let v := toLp 2 (A *ᵥ ofLp z)
  have h (j : Fin 2) : |v j| ≤ ‖z‖ :=
    (PiLp.norm_apply_le v j).trans ((A.l2_opNorm_mulVec z).trans
      ((mul_le_mul_of_nonneg_right hn (norm_nonneg z)).trans_eq (one_mul _)))
  change |v k * v l| ≤ _
  rw [abs_mul, sq]
  exact mul_le_mul (h k) (h l) (abs_nonneg _) (norm_nonneg _)

private theorem unitError_integrable (P : Measure Ω) [IsProbabilityMeasure P]
    (R : Fin n → Ω → E) (S : Matrix I I ℝ) (hS : S.PosSemidef)
    (hlaw : ∀ i, HasLaw (R i) (multivariateGaussian 0 S) P) (dim : 2 ≤ N) (x y : ℝ) (k l : Fin 2) :
    Integrable (fun ω ↦ |pooledUnitEntry dim x y (fun t ↦ R t ω) k l -
      fullUnitEntry S dim x y (fun t ↦ R t ω) k l|) P := by
  let r (ω : Ω) := fun i ↦ R i ω
  have hr : AEMeasurable r P := .of_eval fun i ↦ (hlaw i).aemeasurable
  let d i (ω : Ω) := oneDeletedScoreDirection dim x y 0 (r ω) i
  have hfit (i : Fin n) : AEMeasurable (d i) P :=
    (measurable_oneDeletedScoreDirection dim x y 0 i).comp_aemeasurable hr
  have hfi (i : Fin n) : Integrable (fun ω ↦ scoreMomentEntry (d i ω).1 (d i ω).2 k l (R i ω)) P := by
    have hz := (hlaw i).memLp (IsGaussian.memLp_two_id (μ := multivariateGaussian 0 S))
    have hzi := (memLp_two_iff_integrable_sq_norm hz.aestronglyMeasurable).1 hz
    have hm := ((measurable_scoreMomentEntry (measurable_fst.comp measurable_fst)
      (measurable_snd.comp measurable_fst) measurable_snd k l).comp_aemeasurable
        ((hfit i).prodMk (hlaw i).aemeasurable))
    apply hzi.mono hm.aestronglyMeasurable
    filter_upwards with ω
    have hb : ‖(d i ω).1‖ ≤ 1 ∧ ‖(d i ω).2‖ ≤ 1 :=
      blockScoreDirection_norm_le_one 0 _ (by simp) (by simp)
    change |scoreMomentEntry (d i ω).1 (d i ω).2 k l (R i ω)| ≤ |‖R i ω‖^2|
    rw [abs_of_nonneg (sq_nonneg ‖R i ω‖)]
    exact abs_score_le hb.1 hb.2 k l (R i ω)
  have hpi : Integrable (fun ω ↦ pooledUnitEntry dim x y (r ω) k l) P :=
    (integrable_finsetSum Finset.univ (fun i _ ↦ hfi i)).const_mul _
  have hwi : Integrable (fun ω ↦ fullUnitEntry S dim x y (r ω) k l) P := by
    apply (integrable_const ‖S‖).mono
      ((measurable_fullUnitEntry S dim x y k l).comp_aemeasurable hr).aestronglyMeasurable
    filter_upwards with ω
    simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg S)] using
      abs_fullUnitEntry_le S hS dim x y (r ω) k l
  exact (hpi.sub hwi).abs

variable {pDim qDim : ℕ → ℕ} {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)]
local notation "Idx" n => Fin (pDim n) ⊕ Fin (qDim n)

/-- At a deterministic penalty pair the four entry errors vanish in probability;
at the same time the total pooled squared unit score is at most 2(σ²+1). -/
theorem gaussian_pooledUnit_bad_tendsto_zero
    (P : ∀ n, Measure (W n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → W n → EuclideanSpace ℝ (Idx n))
    (S : ∀ n, Matrix (Idx n) (Idx n) ℝ) (hS : ∀ n, (S n).PosSemidef)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hlaw : ∀ n i, HasLaw (R n i) (multivariateGaussian 0 (S n)) (P n))
    (dim : ∀ n, 2 ≤ Fintype.card (Idx n)) (x y : ℕ → ℝ) {σ ℓ g D : ℝ}
    (hx : ∀ n, ℓ ≤ x n) (hy : ∀ n, ℓ ≤ y n) (hℓ : 0 < ℓ) (hσ : 0 < σ)
    (hM : ∀ n, ‖S n‖ ≤ σ^2) (hg : 0 < g) (hD : 0 ≤ D)
    (hd : ∀ᶠ n in atTop, (Fintype.card (Idx n) : ℝ) ≤ D*n)
    (hgap : Tendsto (fun n ↦ (P n).real {ω |
      g ≤ leadingRidgeGap (dim n) (x n) (y n) (empiricalGram (rowData (R n) ω))}) atTop (𝓝 1)) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n ↦ (P n).real {ω |
      let r := fun v ↦ R n v ω
      let F := pooledUnitEntry (dim n) (x n) (y n) r
      let V := fullUnitEntry (S n) (dim n) (x n) (y n) r
      (∃ k l, t < |F k l - V k l|) ∨ 2*(σ^2+1) < F 0 0 + F 1 1}) atTop (𝓝 0) := by
  let F n (ω : W n) := pooledUnitEntry (dim n) (x n) (y n) (fun i ↦ R n i ω)
  let V n (ω : W n) := fullUnitEntry (S n) (dim n) (x n) (y n) (fun i ↦ R n i ω)
  let e n k l (ω : W n) := |F n ω k l - V n ω k l|
  let s (n : ℕ) (ω : W n) := ∑ k, ∑ l, e n k l ω
  have hi' n k l : Integrable (e n k l) (P n) :=
    unitError_integrable (P n) (R n) (S n) (hS n) (hlaw n) (dim n) (x n) (y n) k l
  have hlim (k l : Fin 2) : Tendsto (fun n ↦ ∫ ω, e n k l ω ∂P n) atTop (𝓝 0) :=
    gaussian_pooledUnitScoreMoments_tendsto_zero P R S hS hi hlaw dim x y hx hy hℓ hσ hM
      hg hD hd hgap (fun _ ↦ 0) (by simp) (by simp) k l
  have recSum n : (∫ ω, s n ω ∂P n) = ∑ k, ∑ l, ∫ ω, e n k l ω ∂P n := by
    simp only [s, integral_finsetSum Finset.univ (fun k _ ↦ integrable_finsetSum Finset.univ
      (fun l _ ↦ hi' n k l)), integral_finsetSum Finset.univ (fun l _ ↦ hi' n _ l)]
  have hsum : Tendsto (fun n ↦ ∫ ω, s n ω ∂P n) atTop (𝓝 0) := by
    simp_rw [recSum, Fin.sum_univ_two]
    simpa only [zero_add] using ((hlim 0 0).add (hlim 0 1)).add ((hlim 1 0).add (hlim 1 1))
  let u := min t 1
  have hu : 0 < u := lt_min ht one_pos
  have upper := hsum.div_const u
  rw [zero_div] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · exact .of_forall fun _ ↦ measureReal_nonneg
  apply Filter.Eventually.of_forall
  intro n
  have he (ω : W n) (k l : Fin 2) : e n k l ω ≤ s n ω :=
    (Finset.single_le_sum (f := fun j ↦ e n k j ω) (fun j _ ↦ abs_nonneg _) (Finset.mem_univ l)).trans
      (Finset.single_le_sum (f := fun j ↦ ∑ u : Fin 2, e n j u ω)
        (fun j _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k))
  have hsub : {ω | (∃ k l, t < e n k l ω) ∨ 2*(σ^2+1) < F n ω 0 0 + F n ω 1 1} ⊆
      {ω | u ≤ s n ω} := by
    intro ω hb
    rcases hb with ⟨k,l,h⟩ | h
    · exact ((min_le_left _ _).trans h.le).trans (he ω k l)
    · by_contra hn
      change ¬u ≤ s n ω at hn
      have hs : s n ω < 1 := (lt_of_not_ge hn).trans_le (min_le_right t 1)
      have hd' (k : Fin 2) : F n ω k k ≤ σ^2 + 1 := by
        have hh := ((le_abs_self (F n ω k k - V n ω k k)).trans (he ω k k)).trans hs.le
        have hV := (le_abs_self (V n ω k k)).trans ((abs_fullUnitEntry_le (S n) (hS n)
          (dim n) (x n) (y n) (fun i ↦ R n i ω) k k).trans (hM n))
        linarith
      linarith [hd' 0,hd' 1]
  have hMark := mul_meas_ge_le_integral_of_nonneg (μ := P n) (f := s n)
    (.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (integrable_finsetSum Finset.univ fun k _ ↦ integrable_finsetSum Finset.univ fun l _ ↦ hi' n k l) u
  exact (measureReal_mono hsub).trans ((le_div_iff₀ hu).2 (by simpa only [mul_comm] using hMark))

end Papers.arxiv_2612_50207
