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

public import Papers.HeineShephard.Five.SharpCoefficients

/-!
# Quantitative separation from the volume locus

The separated-index inequalities imply Minkowski's first inequality.
When the first step of the sequence is decreasing, they also give the
stronger quadratic bound used below. This avoids dimension-dependent
estimates on derivatives of powers at the boundary of the simplex.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison.Sharp

open VolumePolynomials BinarySequences Approximation

variable {m n d : ℕ} {i j : Fin n} {h : ℝ}

/-- Minkowski's first inequality in the coordinates used in the paper. -/
theorem minkowski (hd : 0 < d) {u : ℕ → ℝ} (hc : Criterion d u) :
    u 0 ^ (d - 1) * u d ≤ u 1 ^ d := by
  have he (k : ℕ) (hk : k < d) : u 0 ^ k * u (k + 1) ≤ u 1 ^ (k + 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        _ = u 0 ^ k * (u 0 * u (k + 1 + 1)) := by rw [pow_succ, mul_assoc]
        _ ≤ u 0 ^ k * (u 1 * u (k + 1)) :=
          mul_le_mul_of_nonneg_left (hc.2 1 (k + 1) le_rfl (by omega) hk)
            (pow_nonneg (hc.1 _ (by omega)) _)
        _ = (u 0 ^ k * u (k + 1)) * u 1 := by ring
        _ ≤ _ := by
          rw [pow_succ (u 1) (k + 1)]
          exact mul_le_mul_of_nonneg_right (ih (by omega)) (hc.1 _ hd)
  simpa only [Nat.sub_add_cancel hd] using he (d - 1) (by omega)

private theorem descending_bound (hd : 2 ≤ d) {u : ℕ → ℝ} (hc : Criterion d u)
    (hu : u 1 < u 0) : u 0 * u d ≤ u 1 ^ 2 := by
  have hp := (hc.1 1 (by omega)).trans_lt hu
  have he (k : ℕ) (hk : k + 1 ≤ d) : u (k + 1) ≤ u 1 := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      apply le_of_mul_le_mul_left _ hp
      exact (hc.2 1 (k + 1) le_rfl (by omega) hk).trans
        (mul_le_mul hu.le (ih (by omega)) (hc.1 _ (by omega)) hp.le)
  have hlo : u (d - 1) ≤ u 1 := by
    simpa only [show d - 2 + 1 = d - 1 by omega] using he (d - 2) (by omega)
  have hh := hc.2 1 (d - 1) le_rfl (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ d), Nat.sub_self] at hh
  exact hh.trans (by rw [pow_two]; exact mul_le_mul_of_nonneg_left hlo (hc.1 _ (by omega)))

/-- A perturbation of size less than δ/8 cannot repair the discrepancy
between a first entry A + δ, a second entry A, and a last entry ≥ A. -/
private theorem separated (hd : 2 ≤ d) {u : ℕ → ℝ} (hc : Criterion d u)
    {A δ r : ℝ} (hp : 0 < δ) (hb : δ ≤ A) (hr : 0 ≤ r)
    (h₀ : A + δ - r ≤ u 0) (h₁ : u 1 ≤ A + r) (h₂ : A - r ≤ u d) :
    δ / 8 ≤ r := by
  by_contra! h
  have hu : u 1 < u 0 := by linarith
  have he : (A + δ - r) * (A - r) ≤ (A + r) ^ 2 :=
    (mul_le_mul h₀ h₂ (by linarith) (hc.1 _ (by omega))).trans
      ((descending_bound hd hc hu).trans (pow_le_pow_left₀ (hc.1 _ (by omega)) h₁ _))
  nlinarith only [he, mul_lt_mul_of_pos_right h (hp.trans_le hb),
    mul_le_mul_of_nonneg_right hb hr, mul_pos hp (hp.trans_le hb)]

theorem form_gap (m : ℕ) (hh : 0 < h) (hij : i ≠ j) {c : Coefficients n (m + 2)}
    (hc : c ∈ VolumeLocus n (m + 2)) : defect m h / 8 ≤ gap (form m h i j) c := by
  have h₀ := abs_le.mp (M_gap i j (form m h i j) c (show 0 ≤ m + 2 by omega))
  have h₁ := abs_le.mp (M_gap i j (form m h i j) c (show 1 ≤ m + 2 by omega))
  have h₂ := abs_le.mp (M_gap i j (form m h i j) c (le_refl (m + 2)))
  rw [M_zero _ hh hij] at h₀
  rw [M_one _ hh hij] at h₁
  rw [M_last _ hh hij] at h₂
  obtain ⟨hp, hb⟩ := defect_bounds m hh
  apply separated (A := a h - b h + defect m h) (by omega) (M_criterion (by omega) hij hc) hp
  · unfold a b
    linarith
  · exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  · linarith
  · linarith
  · linarith

end Papers.HeineShephard.Comparison.Sharp

end
