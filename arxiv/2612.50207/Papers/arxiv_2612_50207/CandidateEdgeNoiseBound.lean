/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CandidateEdgeTrialBounds
public import Papers.arxiv_2612_50207.CandidateEdgeMinimum
public import Papers.arxiv_2612_50207.GaussianSampleCovariance
import Mathlib.Tactic

/-! # Comparison of the candidate edge with the Gaussian noise-root bound -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

private theorem compare_trial_bounds {e G l H : ℝ} (hG : 0 < G) (hl : 0 < l)
    (hH : 4*(G+1) ≤ H) (hsmall : e^2 ≤ G/(G+l)) (hlarge : e^2 ≤ (2*(G+1)/l)^2) :
    e ≤ H/(l+H) := by
  have hHpos : 0 < H := by linarith
  by_cases hlH : l ≤ H
  · apply le_of_sq_le_sq (hsmall.trans ?_) (by positivity)
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hcore : G*(2*H+l) ≤ H^2 := calc
      G*(2*H+l) ≤ G*(3*H) := mul_le_mul_of_nonneg_left (by linarith) hG.le
      _ ≤ H^2 := by nlinarith only [mul_le_mul_of_nonneg_right
                                      (show 3*G ≤ H by linarith) hHpos.le]
    nlinarith only [mul_le_mul_of_nonneg_left hcore hl.le]
  · refine (le_of_sq_le_sq hlarge (by positivity)).trans ?_
    rw [div_le_div_iff₀ hl (by positivity)]
    calc
      2*(G+1)*(l+H) ≤ 2*(G+1)*(2*l) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ H*l := by nlinarith only [mul_le_mul_of_nonneg_right hH hl.le]

/-- The explicit Gaussian upper bound for the noise roots also dominates the candidate edge.
The two trial coordinates are the larger aspect ratio divided by the smaller penalty,
and one. They give complementary bounds for small and large penalties. -/
theorem candidateEdge_le_gaussianNoiseBound {g k x y : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) :
    let M := gaussianDesignBound (2*(g+k+1)) 1
    (candidateEdgeValues g k (x, y)).1 ≤ 1 - min x y / (max x y + M^2) := by
  intro M
  let G := max g k
  let l := min x y
  have hG : 0 < G := hg.trans_le (le_max_left _ _)
  have hl : 0 < l := lt_min hx hy
  have hGsum : G ≤ g+k := max_le (by linarith) (by linarith)
  have hM : 4*(G+1) ≤ M := by
    dsimp only [M, gaussianDesignBound]
    linarith only [hGsum, hg, hk]
  have hMone : 1 ≤ M := by linarith
  have hH : 4*(G+1) ≤ M^2 := hM.trans (by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hMone) (zero_le_one.trans hMone)])
  have hsmall := (candidateEdge_sq_le_scalarSpectralSq hg hk hx hy (div_pos hG hl)).trans
    (scalarSpectralSq_ratio_trial_le hg hk hx hy)
  have hlarge := (candidateEdge_sq_le_scalarSpectralSq hg hk hx hy zero_lt_one).trans
    (scalarSpectralSq_one_trial_le hg hk hx hy)
  have hden : 0 < l+M^2 := by positivity
  have horder : l/(max x y+M^2) ≤ l/(l+M^2) :=
    div_le_div_of_nonneg_left hl.le hden
      (add_le_add (le_trans (min_le_left x y) (le_max_left x y)) (le_refl _))
  calc
    (candidateEdgeValues g k (x, y)).1 ≤ M^2/(l+M^2) :=
      compare_trial_bounds hG hl hH hsmall hlarge
    _ = 1 - l/(l+M^2) := by field_simp; ring
    _ ≤ _ := sub_le_sub_left horder 1

end Papers.arxiv_2612_50207.SphericalDesign
