/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Hien Dang, Pratik Patil, and Alessandro Rinaldo, High-Dimensional Prediction with Covariate
Measurement Error: Minimax Rates and Spectral Instance Optimality (2026).
https://arxiv.org/abs/2612.42617v1 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Adapted from the authors' Lean companion at https://pratikpatil.io/lean/measurement-error/.
-/

public import Papers.arxiv_2612_42617.MinimaxModel
public import Papers.arxiv_2612_42617.BinaryTesting
public import Papers.arxiv_2612_42617.SphericalPacking
public import Papers.arxiv_2612_42617.RotationFano

/-! # The covariance orientation contribution to the minimax risk -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- Uniform coefficient in the joint rotation KL bound. -/
noncomputable def rotationKLConstant (ν R cMax dMax : ℝ) (σ₀sq : ℝ≥0) : ℝ :=
  1 / 2 + 9 / 8 * (R ^ 2 * cMax * dMax ^ (ν - 1) / (σ₀sq : ℝ))

/-- A single testing scale for both the binary and multiclass experiments. -/
noncomputable def rotationFraction (K : ℝ) : ℝ := min 1 (min (1 / (8 * K)) (Real.log 2 / (32 * K)))

theorem rotationFraction_bounds {K : ℝ} (hK : 0 < K) :
    0 < rotationFraction K ∧ rotationFraction K ≤ 1 ∧
      K * rotationFraction K ≤ 1 / 8 ∧ K * rotationFraction K ≤ Real.log 2 / 32 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbin : rotationFraction K ≤ 1 / (8 * K) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hmulti : rotationFraction K ≤ Real.log 2 / (32 * K) :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨lt_min (by norm_num) (lt_min (by positivity) (by positivity)), min_le_left _ _, ?_, ?_⟩
  · have h := (le_div_iff₀ (show 0 < 8 * K by positivity)).mp hbin
    linarith [show rotationFraction K * (8 * K) = 8 * (K * rotationFraction K) by ring]
  · have h := (le_div_iff₀ (show 0 < 32 * K by positivity)).mp hmulti
    linarith [show rotationFraction K * (32 * K) = 32 * (K * rotationFraction K) by ring]

/-- All affected coordinates except the coordinate carrying the source signal. -/
noncomputable def rotationTail (d : Fin p → ℝ) (c : ℝ≥0) (k : Fin p) : Finset (Fin p) :=
  (Finset.univ.filter fun j => d j ≤ (c : ℝ)).erase k

/-- The contribution of coordinate k scaled by the available rotation directions. -/
noncomputable def rotationRate (n : ℕ) (d : Fin p → ℝ) (c : ℝ≥0) (k : Fin p) (ν R : ℝ) : ℝ :=
  min 1 (((rotationTail d c k).card : ℝ) / n) *
    (R ^ 2 * (c : ℝ) ^ 2 * d k ^ (ν + 1) / ((c : ℝ) + d k) ^ 3)

private theorem gaussianRisk_le_worst {spectra : Set (Fin p → ℝ)} {ν R : ℝ} {D : Covariance p}
    {θ : Feature p} (hs : InOrientedSourceBall spectra ν R D θ) {c : ℝ≥0} (hc : 0 < c)
    (σ₀sq : ℝ≥0) (fit : ObservedTraining n p → Feature p) :
    learningRisk (observedTrainingLaw (gaussianLatentLaw n D c σ₀sq) θ) D c θ fit ≤
      worstLearningRisk spectra ν R c σ₀sq fit := by
  simpa only [modelLearningRisk_of_pos _ _ hc] using
    modelLearningRisk_le_worstLearningRisk hs (gaussianLatentLaw_admissible n D c σ₀sq) fit

private theorem rotationMulticlass_le_worst {spectra : Set (Fin p → ℝ)} {d : Fin p → ℝ}
    (hmem : d ∈ spectra) (hd : ∀ i, 0 ≤ d i) (hn : 0 < n) (k : Fin p) (hdk : 0 < d k)
    {c σ₀sq : ℝ≥0} (hc : 0 < c) (hσ : 0 < σ₀sq) {ν R cMax dMax : ℝ}
    (hν : 1 ≤ ν) (hR : 0 ≤ R) (hcMax : (c : ℝ) ≤ cMax) (hdMax : d k ≤ dMax)
    (T : Finset (Fin p)) (hk : k ∉ T) (hT : ∀ j ∈ T, d j ≤ (c : ℝ))
    {ε t : ℝ} (hε : 0 ≤ ε ∧ ε ≤ 1) (ht₀ : 0 ≤ t)
    (ht : t ^ 2 = ε * min 1 ((T.card : ℝ) / n) * ((c : ℝ) / ((c : ℝ) + d k)))
    {M : ℕ} (hcard : 4 ≤ M) (v : Fin M → Fin p → ℝ) (hv : ∀ i j, j ∉ T → v i j = 0)
    (hunit : ∀ i, v i ⬝ᵥ v i = 1)
    (hpack : ∀ i j, j ≠ i → (1 / 2 : ℝ) ≤ ‖(WithLp.toLp 2 (v j - v i) : Feature p)‖ ^ 2)
    (hbudget : rotationKLConstant ν R cMax dMax σ₀sq * (ε * (T.card : ℝ)) ≤ Real.log M / 4)
    (fit : ObservedTraining n p → Feature p) (hfit : Measurable fit) :
    ENNReal.ofReal (ε * min 1 ((T.card : ℝ) / n) *
      (R ^ 2 * (c : ℝ) ^ 2 * d k ^ (ν + 1) / ((c : ℝ) + d k) ^ 3) * (1/2) / 64) ≤
      worstLearningRisk spectra ν R c σ₀sq fit := by
  let U i := planeRotation k (v i) t
  let D i := U i * diagonal d * (U i)ᵀ
  have h := ofReal_le_iSup_planeRotation_learningRisk_of_fano hn
    (ι := Fin M) (by simpa using hcard) d hd k hdk hc hσ T hk hT v hv
      hunit hν hcMax hdMax hε ht₀ ht hpack
    (by simpa only [rotationKLConstant, Fintype.card_fin] using hbudget)
    (gaussianLatentLaw_design n (diagonal d) c σ₀sq) (fun i =>
      gaussianLatentLaw_design n (D i) c σ₀sq)
    (gaussianLatentLaw_noise n _ c σ₀sq) (fun i => gaussianLatentLaw_noise n (D i) c σ₀sq)
    (gaussianLatentLaw_indep n _ c σ₀sq) (fun i => gaussianLatentLaw_indep n (D i) c σ₀sq) fit hfit
  refine h.trans (iSup_le fun i => gaussianRisk_le_worst ?_ hc σ₀sq fit)
  exact rotated_single_inOrientedSourceBall hmem hd _
    (planeRotation_mul_transpose k (v i) t (hv i k hk)
    (hunit i)) ν hR k

/-- A single uniform constant controls the rotation contribution for every admissible
spectrum and every active coordinate. The risk is the full model minimax risk. -/
theorem rotationRate_le_minimaxLearningRisk {spectra : Set (Fin p → ℝ)} {d : Fin p → ℝ}
    (hmem : d ∈ spectra) (hd : ∀ i, 0 ≤ d i) (hn : 0 < n) (k : Fin p) (hdk : 0 < d k)
    {c σ₀sq : ℝ≥0} (hσ : 0 < σ₀sq) {ν R cMax dMax : ℝ} (hν : 1 ≤ ν) (hR : 0 ≤ R)
    (hcMax : (c : ℝ) ≤ cMax) (hdMax : d k ≤ dMax) :
    ENNReal.ofReal (rotationFraction (rotationKLConstant ν R cMax dMax σ₀sq) / 128 *
      rotationRate n d c k ν R) ≤ minimaxLearningRisk n spectra ν R c σ₀sq := by
  classical
  rcases eq_or_lt_of_le (show 0 ≤ c from bot_le) with heq | hc
  · subst c
    simp [rotationRate]
  let T := rotationTail d c k
  have hk : k ∉ T := Finset.notMem_erase _ _
  have hT (j : Fin p) (hj : j ∈ T) : d j ≤ (c : ℝ) :=
    (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
  have hzero : T.card = 0 → rotationRate n d c k ν R = 0 := by
    intro hz
    simp [rotationRate, ← show T = rotationTail d c k from rfl, hz]
  by_cases hm : T.card = 0
  · simp [hzero hm]
  let K := rotationKLConstant ν R cMax dMax σ₀sq
  have hdMax₀ := (hd k).trans hdMax
  have hcMax₀ := c.coe_nonneg.trans hcMax
  have hK : 0 < K := by dsimp [K, rotationKLConstant]; positivity
  let ε := rotationFraction K
  obtain ⟨hε₀, hε₁, hbin, hmulti⟩ := rotationFraction_bounds hK
  let α := min 1 ((T.card : ℝ) / n)
  have hα : 0 ≤ α := le_min zero_le_one (by positivity)
  let amp := R ^ 2 * (c : ℝ) ^ 2 * d k ^ (ν + 1) / ((c : ℝ) + d k) ^ 3
  have hamp : 0 ≤ amp := by dsimp [amp]; positivity
  have hrate : rotationRate n d c k ν R = α * amp := rfl
  let t := Real.sqrt (ε * α * ((c : ℝ) / ((c : ℝ) + d k)))
  have ht : t^2 = ε * α * ((c : ℝ) / ((c : ℝ) + d k)) :=
    Real.sq_sqrt (mul_nonneg (mul_nonneg hε₀.le hα) (by positivity))
  change ENNReal.ofReal (ε / 128 * _) ≤ _
  rw [hrate]
  apply le_minimaxLearningRisk
  intro fit hfit
  by_cases hone : T.card = 1
  · obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hm)
    let v : Fin p → ℝ := Pi.single j 1
    have hv (i : Fin p) (hi : i ∉ T) : v i = 0 := by
      have hij : i ≠ j := fun e => hi (e.symm ▸ hj)
      exact Pi.single_eq_of_ne hij _
    have hu : v ⬝ᵥ v = 1 := by simp [v]
    let U := planeRotation k v t
    let D := U * diagonal d * Uᵀ
    have hbud : K * (ε * (T.card : ℝ)) ≤ 1 / 8 := by simpa [hone] using hbin
    have hb := ofReal_le_max_planeRotationPair_learningRisk_of_klDiv hn d hd k hdk hc hσ T hk hT
      v hv hu hν hcMax hdMax ⟨hε₀.le,hε₁⟩ (Real.sqrt_nonneg _) ht hbud
      (gaussianLatentLaw_design n (diagonal d) c σ₀sq) (gaussianLatentLaw_design n D c σ₀sq)
      (gaussianLatentLaw_noise n _ c σ₀sq) (gaussianLatentLaw_noise n _ c σ₀sq)
      (gaussianLatentLaw_indep n _ c σ₀sq) (gaussianLatentLaw_indep n _ c σ₀sq) fit hfit
    refine le_trans ?_ (hb.trans (max_le (gaussianRisk_le_worst ?_ hc σ₀sq fit)
      (gaussianRisk_le_worst ?_ hc σ₀sq fit)))
    · apply ENNReal.ofReal_le_ofReal
      change ε / 128 * (α * amp) ≤ 3 / 128 * ε * α * amp
      have hnon := mul_nonneg (mul_nonneg hε₀.le hα) hamp
      linarith only [show 0 ≤ ε * α * amp from hnon,
        show ε / 128 * (α * amp) = (ε * α * amp) / 128 by ring,
        show 3 / 128 * ε * α * amp = 3 * (ε * α * amp) / 128 by ring]
    · rw [← diagonalSource_single]
      apply diagonal_inOrientedSourceBall hmem hd
      simp [Real.norm_eq_abs, abs_of_nonneg hR]
    · exact rotated_single_inOrientedSourceBall hmem hd U
        (planeRotation_mul_transpose k v t (hv k hk) hu)
        ν hR k
  · obtain ⟨M, v, hfour, hlog, hv, hu, hsep⟩ := exists_supported_sphericalPacking T (by omega)
    have hbudget : K * (ε * (T.card : ℝ)) ≤ Real.log M / 4 := calc
      _ = (K * ε) * (T.card : ℝ) := by ring
      _ ≤ (Real.log 2 / 32) * (T.card : ℝ) := mul_le_mul_of_nonneg_right hmulti (by positivity)
      _ = (Real.log 2 / 8 * (T.card : ℝ)) / 4 := by ring
      _ ≤ Real.log M / 4 := by linarith
    have h := rotationMulticlass_le_worst hmem hd hn k hdk hc hσ hν hR hcMax hdMax T hk hT
      ⟨hε₀.le, hε₁⟩ (Real.sqrt_nonneg _) ht hfour v hv hu hsep hbudget fit hfit
    refine le_trans (le_of_eq ?_) h
    apply congrArg ENNReal.ofReal
    change ε / 128 * (α * amp) = ε * α * amp * (1/2) / 64
    ring

end Papers.arxiv_2612_42617
