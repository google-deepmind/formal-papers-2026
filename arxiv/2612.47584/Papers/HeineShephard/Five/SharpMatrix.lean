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

public import Papers.HeineShephard.Five.Sharpness
public import Papers.HeineShephard.Five.MatrixLevels

/-!
# Sharp rate for the cumulative quadratic tests

Equation (5.7) gives the upper estimate at the last level. The same
example as in Proposition 5.3 passes every earlier test and supplies the
matching lower estimate.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison

open VolumePolynomials CoeffSpace Approximation MvPolynomial

variable {n d s : ℕ}

theorem matrixLevel_compact (hn : 0 < n) (d s : ℕ) : IsCompact (matrixLevel n d s) := by
  obtain ⟨Q, _, hQ⟩ := matrixLevel_quadratics hn d s
  refine (isCompact_Icc (a := (0 : Coefficients n d)) (b := 1)).of_isClosed_subset ?_
    (fun _ h => ⟨h.1.1, h.1.coord_le_one⟩)
  have he : matrixLevel n d s =
      {x | InSimplex x ∧ ∀ p ∈ Q, 0 ≤ eval₂ (algebraMap ℚ ℝ) x p} := Set.ext hQ
  rw [he]
  simp only [InSimplex, Set.ofPred_and, Set.ofPred_forall]
  refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_eq (continuous_coefficientSum n d) continuous_const)).inter ?_
  refine isClosed_iInter fun p => isClosed_iInter fun _ => ?_
  apply isClosed_le continuous_const
  simp only [eval₂_eq_eval_map]
  exact MvPolynomial.continuous_eval _

theorem matrixLevel_near (hn : 0 < n) (hd : 0 < d) (hs : 0 < s) {c : Coefficients n d}
    (hc : c ∈ matrixLevel n d s) : Near c ((16 * (d : ℝ)^3 + 1) / s) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  exact (grid_matrix_bounds hn hd hs).2 ⟨hc.1, hc.2 _ (Nat.lt_succ_self t)⟩

/-- The order assertion of Theorem 2 for the sets defined by homogeneous
quadratic inequalities, with an attained maximum at every positive level. -/
theorem matrixLevel_bounds (hd : 2 ≤ d) :
    0 < sharpConstant d ∧ ∀ n : ℕ, 2 ≤ n → ∀ s : ℕ, 0 < s →
      ∃ c ∈ matrixLevel n d s, IsMaxOn distOne (matrixLevel n d s) c ∧
        sharpConstant d / s ≤ distOne c ∧ distOne c ≤ (16 * (d : ℝ)^3 + 1) / s := by
  refine ⟨sharpConstant_pos (by omega), fun n hn s hs => ?_⟩
  have hn' : 0 < n := by omega
  have hd' : 0 < d := by omega
  obtain ⟨x, hx, h⟩ := sharp_example hn hd hs
  have hx' := level_subset_matrixLevel hn' hd' hs hx
  obtain ⟨c, hc, hm⟩ := (matrixLevel_compact hn' d s).exists_isMaxOn
    ⟨x, hx'⟩ (continuous_distOne hn hd).continuousOn
  obtain ⟨_, _, _, hb⟩ := nearest hn hd c
  obtain ⟨y, hy, he⟩ := matrixLevel_near hn' hd' hs hc
  exact ⟨c, hc, hm, h.trans (hm hx'), (hb y hy).trans he⟩

end Papers.HeineShephard.Comparison

end
