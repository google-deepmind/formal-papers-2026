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

public import Papers.arxiv_2612_42617.LatentMinimaxLower

/-!
# Noise minimax lower bound and spherical packing (Appendix D)

The rotation argument is uniform in the choice of the active coordinate.
The maximum is taken at fixed spectrum before taking the class supremum.
-/

@[expose] public section

open scoped ENNReal NNReal

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- The threshold is inclusive, and only the chosen coordinate is removed. -/
theorem rotationTail_eq_filter (d : Fin p → ℝ) (c : ℝ≥0) (k : Fin p) :
    rotationTail d c k = Finset.univ.filter (fun j => j ≠ k ∧ d j ≤ (c : ℝ)) := by
  ext j
  simp [rotationTail]

/-- The maximum over positive eigenvalues in Proposition D.2. We extend it
by zero to a spectrum with no positive eigenvalues. -/
noncomputable def rotationMaximum (n : ℕ) (d : Fin p → ℝ) (c : ℝ≥0) (ν R : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ k, 0 < d k ∧ r = rotationRate n d c k ν R}

/-- For a nonzero positive semidefinite spectrum the maximum is attained,
including when the measurement variance or every affected count is zero. -/
theorem rotationMaximum_attained {d : Fin p → ℝ} (hpos : ∃ k, 0 < d k)
    (n : ℕ) (c : ℝ≥0) (ν R : ℝ) :
    ∃ k, 0 < d k ∧ rotationMaximum n d c ν R = rotationRate n d c k ν R ∧
      ∀ j, 0 < d j → rotationRate n d c j ν R ≤ rotationRate n d c k ν R := by
  let A := Finset.univ.filter (fun k => 0 < d k)
  obtain ⟨j,hj⟩ := hpos
  obtain ⟨k,hk,hmax⟩ := A.exists_max_image (fun i => rotationRate n d c i ν R)
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  have hdk := (Finset.mem_filter.mp hk).2
  have hle (i) (hi : 0 < d i) := hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  refine ⟨k, hdk, ?_, hle⟩
  apply IsGreatest.csSup_eq
  refine ⟨⟨k, hdk, rfl⟩, ?_⟩
  rintro _ ⟨i, hi, rfl⟩
  exact hle i hi

private theorem rotationMaximum_empty {d : Fin p → ℝ} (h : ¬ ∃ k, 0 < d k)
    (n : ℕ) (c : ℝ≥0) (ν R : ℝ) : rotationMaximum n d c ν R = 0 := by
  have hzero (k) : ¬ 0 < d k := fun hk => h ⟨k, hk⟩
  simp [rotationMaximum, hzero]

theorem rotationMaximum_nonneg (n : ℕ) (d : Fin p → ℝ) (c : ℝ≥0) (ν R : ℝ) :
    0 ≤ rotationMaximum n d c ν R := by
  by_cases h : ∃ k, 0 < d k
  · obtain ⟨k, hk, heq, _⟩ := rotationMaximum_attained h n c ν R
    rw [heq, rotationRate]
    positivity
  · exact (rotationMaximum_empty h n c ν R).ge

/-- Identify the real maximum with the indexed supremum in the general lower bound. -/
theorem ofReal_rotationMaximum_eq_iSup (n : ℕ) (d : Fin p → ℝ) (c : ℝ≥0) (ν R : ℝ) :
    ENNReal.ofReal (rotationMaximum n d c ν R) =
      ⨆ (k : Fin p) (_ : 0 < d k), ENNReal.ofReal (rotationRate n d c k ν R) := by
  by_cases h : ∃ k, 0 < d k
  · obtain ⟨k, hk, heq, hmax⟩ := rotationMaximum_attained h n c ν R
    rw [heq]
    exact le_antisymm (le_iSup_of_le k (le_iSup_of_le hk le_rfl))
      (iSup_le fun i => iSup_le fun hi => ENNReal.ofReal_le_ofReal (hmax i hi))
  · have hzero (k) : ¬ 0 < d k := fun hk => h ⟨k, hk⟩
    simp [rotationMaximum_empty h, hzero]

/-- The explicit constant is the same for the binary and packing arguments. -/
theorem rotationMaximum_le_minimaxLearningRisk {spectra : Set (Fin p → ℝ)}
    {ν R dMax cMax : ℝ} {c σ₀sq : ℝ≥0} (hn : 0 < n) (hν : 1 ≤ ν) (hR : 0 ≤ R)
    (hσ : 0 < σ₀sq) (hc : (c : ℝ) ≤ cMax)
    (hd : ∀ d ∈ spectra, ∀ i, 0 ≤ d i ∧ d i ≤ dMax) :
    ENNReal.ofReal (rotationFraction (rotationKLConstant ν R cMax dMax σ₀sq) / 128) *
      (⨆ d ∈ spectra, ENNReal.ofReal (rotationMaximum n d c ν R)) ≤
      minimaxLearningRisk n spectra ν R c σ₀sq := by
  simp only [ofReal_rotationMaximum_eq_iSup, ENNReal.mul_iSup, iSup_le_iff]
  intro d hmem k hk
  have hM := (hd d hmem k).1.trans (hd d hmem k).2
  have hcM := c.coe_nonneg.trans hc
  have hK : 0 < rotationKLConstant ν R cMax dMax σ₀sq := by
    unfold rotationKLConstant
    positivity
  rw [← ENNReal.ofReal_mul (div_nonneg (rotationFraction_bounds hK).1.le (by norm_num))]
  exact rotationRate_le_minimaxLearningRisk hmem (fun i => (hd d hmem i).1)
    hn k hk hσ hν hR hc (hd d hmem k).2

/-- Proposition D.2. One positive constant works simultaneously for all sample
sizes, dimensions, admissible covariance classes and measurement variances. -/
theorem noise_minimax_lower_bound (ν R dMax cMax : ℝ) (σ₀sq : ℝ≥0)
    (hν : 1 ≤ ν) (hR : 0 ≤ R) (hdMax : 0 ≤ dMax) (hcMax : 0 ≤ cMax) (hσ : 0 < σ₀sq) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n p : ℕ), 0 < n → ∀ spectra : Set (Fin p → ℝ),
      (∀ d ∈ spectra, ∀ i, 0 ≤ d i ∧ d i ≤ dMax) → ∀ c : ℝ≥0, (c : ℝ) ≤ cMax →
      ENNReal.ofReal C * (⨆ d ∈ spectra, ENNReal.ofReal (rotationMaximum n d c ν R)) ≤
        minimaxLearningRisk n spectra ν R c σ₀sq := by
  have hK : 0 < rotationKLConstant ν R cMax dMax σ₀sq := by
    unfold rotationKLConstant
    positivity
  refine ⟨rotationFraction (rotationKLConstant ν R cMax dMax σ₀sq) / 128,
    div_pos (rotationFraction_bounds hK).1 (by norm_num), ?_⟩
  intro n p hn spectra hd c hc
  exact rotationMaximum_le_minimaxLearningRisk hn hν hR hσ hc hd

/-- Theorem 4.1 sums the latent and noise terms at the same spectrum. -/
theorem generalLowerRate_eq_sup_sum (n : ℕ) (spectra : Set (Fin p → ℝ))
    (ν R : ℝ) (c σ₀sq : ℝ≥0) :
    generalLowerRate n spectra ν R c σ₀sq =
      ⨆ d ∈ spectra, ENNReal.ofReal
        (classStructuredRate n {d} c σ₀sq ν R + rotationMaximum n d c ν R) := by
  unfold generalLowerRate
  refine iSup_congr fun d => iSup_congr fun _ => ?_
  rw [ENNReal.ofReal_add (classStructuredRate_nonneg (Set.singleton_nonempty d) c σ₀sq ν R)
    (rotationMaximum_nonneg n d c ν R), ofReal_classStructuredRate_eq_iSup,
    ofReal_rotationMaximum_eq_iSup]
  simp

/-- Lemma D.3 in the Euclidean space of the stated dimension, with the
paper's constants for squared distance and logarithmic packing size. -/
theorem spherical_packing (m : ℕ) (hm : 2 ≤ m) :
    ∃ (M : ℕ) (v : Fin M → EuclideanSpace ℝ (Fin m)), 4 ≤ M ∧
      (∀ i, ‖v i‖ = 1) ∧ (∀ i j, i ≠ j → 1/2 ≤ ‖v i - v j‖^2) ∧
      (Real.log 2 / 8) * (m : ℝ) ≤ Real.log (M : ℝ) := by
  obtain ⟨M, v, hM, hlog, _, hunit, hsep⟩ :=
    exists_supported_sphericalPacking (Finset.univ : Finset (Fin m)) (by simpa using hm)
  refine ⟨M, fun i => WithLp.toLp 2 (v i), hM, fun i => ?_,
    fun i j hij => ?_, by simpa using hlog⟩
  · have hs : ‖(WithLp.toLp 2 (v i) : Feature m)‖^2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simpa only [WithLp.ofLp_toLp, sq, dotProduct] using hunit i
    nlinarith [norm_nonneg (WithLp.toLp 2 (v i) : Feature m)]
  · simpa only [WithLp.toLp_sub] using hsep j i hij

end Papers.arxiv_2612_42617
