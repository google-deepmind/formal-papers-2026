/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.VolumePolynomial.HigherLiftCoordinates

/-!
# The polynomial in (4.1)

We keep ordinary coefficients throughout. To reuse the planar normalization
we change the first variable from x to x/R and interchange y and z.
The equations below justify this change directly on Minkowski sums.
-/

@[expose] public section

namespace Papers.HeineShephard.VolumePolynomials.SectionFour

noncomputable section

open Set Filter PlanarInteraction
open scoped Topology Pointwise

open MvPolynomial

/-- Equation (4.1). The coefficient `b` multiplies all four terms in the middle. -/
def polynomial (R u b : ℝ) : MvPolynomial (Fin 3) ℝ :=
  C u * X 0 ^ 2 * (X 1 + X 2) +
    C b * (X 1 ^ 2 * (X 0 + X 2) + X 2 ^ 2 * (C R * X 0 + X 1)) +
    C (R + 1) * X 0 * X 1 * X 2

theorem homogeneous (R u b : ℝ) : (polynomial R u b).IsHomogeneous 3 := by
  have x (i : Fin 3) := isHomogeneous_X ℝ i
  have c (a : ℝ) := isHomogeneous_C (σ := Fin 3) a
  exact (((c u).mul ((x 0).pow 2) |>.mul ((x 1).add (x 2))).add
    ((c b).mul ((((x 1).pow 2).mul ((x 0).add (x 2))).add
      (((x 2).pow 2).mul (((c R).mul (x 0)).add (x 1)))))).add
        ((((c (R + 1)).mul (x 0)).mul (x 1)).mul (x 2))

/-- The lifted slice from the proof of Theorem 1. The value `k = 0` is the cubic. -/
def lifted (k : ℕ) (R u b : ℝ) : Coefficients 3 (3 + k) :=
  coefficientsOfPolynomial (X 0 ^ k * polynomial R (HigherLift.correction k * u) b)

/-- The coefficient vector of `F_{u,b}` from the paper. -/
def family (R u b : ℝ) : Coefficients 3 3 := coefficientsOfPolynomial (polynomial R u b)

@[simp] theorem lifted_zero (R u b : ℝ) : lifted 0 R u b = family R u b := by
  have hc : HigherLift.correction 0 = 1 := by norm_num [HigherLift.correction]
  simp only [lifted, family, hc, pow_zero, one_mul]

theorem evaluate_lifted (k : ℕ) (R u b : ℝ) (t : Fin 3 → ℝ) :
    evaluate (lifted k R u b) t = t 0 ^ k *
      (HigherLift.correction k * u * t 0 ^ 2 * (t 1 + t 2) +
        b * (t 1 ^ 2 * (t 0 + t 2) + t 2 ^ 2 * (R * t 0 + t 1)) +
        (R + 1) * t 0 * t 1 * t 2) := by
  have hh : (X 0 ^ k * polynomial R (HigherLift.correction k * u) b).IsHomogeneous (3 + k) := by
    simpa only [one_mul, Nat.add_comm] using ((isHomogeneous_X ℝ (0 : Fin 3)).pow k).mul
      (homogeneous R (HigherLift.correction k * u) b)
  rw [lifted, evaluate_eq_polynomial_eval, coefficientPolynomial_coefficientsOfPolynomial _ hh]
  simp only [polynomial, map_add, map_mul, map_pow, eval_C, eval_X]

theorem evaluate_family (R u b : ℝ) (t : Fin 3 → ℝ) :
    evaluate (family R u b) t = u * t 0 ^ 2 * (t 1 + t 2) +
      b * (t 1 ^ 2 * (t 0 + t 2) + t 2 ^ 2 * (R * t 0 + t 1)) +
      (R + 1) * t 0 * t 1 * t 2 := by
  rw [family, evaluate_eq_polynomial_eval,
    coefficientPolynomial_coefficientsOfPolynomial _ (homogeneous R u b)]
  simp only [polynomial, map_add, map_mul, map_pow, eval_C, eval_X]

/-- At the reference point the cubic factors as the volume of a box. -/
theorem reference_value (R : ℝ) (t : Fin 3 → ℝ) :
    evaluate (family R R 1) t = (t 0 + t 2) * (R * t 0 + t 1) * (t 1 + t 2) := by
  rw [evaluate_family]
  ring

private def changeWeights (s : ℝ) (t : Fin 3 → ℝ) : Fin 3 → ℝ := ![s * t 0, t 2, t 1]

private theorem change_weights {d : ℕ} (hd : 0 < d) {c c' : Coefficients 3 d}
    {s m : ℝ} (hs : 0 < s) (hm : 0 < m)
    (h : ∀ t, evaluate c' t = m * evaluate c (changeWeights s t))
    (hc : c ∈ VolumeLocus 3 d) : c' ∈ VolumeLocus 3 d := by
  obtain ⟨K, hK⟩ := smul_mem_volumeLocus hd hc hm.le
  refine ⟨![s • K 0, K 2, K 1], ?_⟩
  intro t ht
  have hn : ∀ i, 0 ≤ changeWeights s t i := by
    intro i
    fin_cases i
    · exact mul_nonneg hs.le (ht 0)
    · exact ht 2
    · exact ht 1
  rw [h, ← evaluate_smul, hK _ hn]
  unfold volumeFunction
  congr 1
  simp only [weightedSum, Fin.sum_univ_three]
  symm
  change t 0 • s • K 0 + t 1 • K 2 + t 2 • K 1 =
    (s * t 0) • K 0 + t 2 • K 1 + t 1 • K 2
  rw [smul_smul, mul_comm (t 0), add_right_comm]

private theorem change_weights_iff {d : ℕ} (hd : 0 < d) {c c' : Coefficients 3 d}
    {s m : ℝ} (hs : 0 < s) (hm : 0 < m)
    (h : ∀ t, evaluate c' t = m * evaluate c (changeWeights s t)) :
    c ∈ VolumeLocus 3 d ↔ c' ∈ VolumeLocus 3 d := by
  refine ⟨change_weights hd hs hm h, change_weights hd (inv_pos.mpr hs) (inv_pos.mpr hm) ?_⟩
  intro t
  have hi : changeWeights s (changeWeights s⁻¹ t) = t := by
    funext i
    fin_cases i <;> simp [changeWeights, hs.ne']
  rw [h, hi, inv_mul_cancel_left₀ hm.ne']

/-- The transformation of parameters applies in every dimension `3 + k`.
Here `s = 1 / R` and `w = u - R`. -/
theorem normalized_iff (k : ℕ) {s b : ℝ} (hs : 0 < s) (hb : 0 < b) (w : ℝ) :
    lifted k s⁻¹ (s⁻¹ + w) b ∈ VolumeLocus 3 (3 + k) ↔
      HigherLift.coefficients k ((s + s ^ 2 * w) / b) s ((1 + s) / (2 * b)) ∈
        VolumeLocus 3 (3 + k) := by
  apply change_weights_iff (by omega) hs (show 0 < 3 / (s ^ k * b) by positivity)
  intro t
  rw [evaluate_lifted, HigherLift.evaluate_coefficients]
  simp [changeWeights, CubicSlice.value, mul_pow]
  field_simp
  ring

end

end Papers.HeineShephard.VolumePolynomials.SectionFour
