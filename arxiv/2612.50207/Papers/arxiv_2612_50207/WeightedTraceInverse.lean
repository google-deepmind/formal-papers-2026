/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.RankOneProjector
public import Papers.arxiv_2612_50207.PosteriorSpectralGap
import Mathlib.Tactic

/-! # The reduced inverse in the posterior trace identity -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℝ}

/-- The last position in the decreasing eigenvalue ordering, expressed as an
index into the orthonormal eigenbasis. -/
noncomputable def posteriorLeastModeIndex (ι : Type*) [Fintype ι]
    (dim : 2 ≤ Fintype.card ι) : ι :=
  Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) ⟨Fintype.card ι - 1, by omega⟩

theorem posteriorLeastModeIndex_eigenvalue (hK : K.IsHermitian) (dim : 2 ≤ Fintype.card ι) :
    hK.eigenvalues (posteriorLeastModeIndex ι dim) =
      hK.eigenvalues₀ ⟨Fintype.card ι - 1, by omega⟩ := by
  simp [posteriorLeastModeIndex, IsHermitian.eigenvalues]

/-- A lower bound for the second smallest eigenvalue bounds every complementary
eigenvalue in absolute value. -/
theorem posteriorLeastModeIndex_gap (hK : K.IsHermitian) (dim : 2 ≤ Fintype.card ι)
    {c : ℝ} (hsecond : c ≤ hK.eigenvalues₀ ⟨Fintype.card ι - 2, by omega⟩) :
    ∀ j, j ≠ posteriorLeastModeIndex ι dim → c ≤ |hK.eigenvalues j| := by
  intro j hj
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have hlast : e.symm j ≠ ⟨Fintype.card ι - 1, by omega⟩ := by
    intro h
    apply hj
    exact (e.apply_symm_apply j).symm.trans (congrArg e h)
  refine (hsecond.trans (hK.eigenvalues₀_antitone ?_)).trans (le_abs_self (hK.eigenvalues j))
  change (e.symm j).val ≤ Fintype.card ι - 2
  have hlt := (e.symm j).isLt
  by_contra! hn
  exact hlast (Fin.ext (by dsimp; omega))

/-- In the orthonormal eigenbasis of the posterior matrix, set the distinguished
coefficient to zero and invert every other eigenvalue. -/
noncomputable def posteriorReducedInverse (hK : K.IsHermitian) (i : ι) :
    Matrix ι ι ℝ :=
  Unitary.conjStarAlgAut ℝ _ hK.eigenvectorUnitary
    (diagonal fun j ↦ if j = i then 0 else (hK.eigenvalues j)⁻¹)

private theorem conjugate_single_diagonal (hK : K.IsHermitian) (i : ι) :
    Unitary.conjStarAlgAut ℝ _ hK.eigenvectorUnitary
      (diagonal fun j ↦ if j = i then (1 : ℝ) else 0) =
      unitVectorProjector (hK.eigenvectorBasis i).ofLp := by
  ext a b
  rw [Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
  simp [mul_diagonal, Matrix.star_apply, unitVectorProjector, vecMulVec_apply]

/-- Multiplication by the posterior matrix gives the orthogonal projector off
the distinguished eigenvector. Its eigenvalue can be zero. -/
theorem posteriorReducedInverse_mul (hK : K.IsHermitian) (i : ι) {c : ℝ} (hc : 0 < c)
    (hgap : ∀ j, j ≠ i → c ≤ |hK.eigenvalues j|) :
    posteriorReducedInverse hK i * K = 1 - unitVectorProjector (hK.eigenvectorBasis i).ofLp := by
  let U := Unitary.conjStarAlgAut ℝ _ hK.eigenvectorUnitary
  have hd : (diagonal fun j ↦ if j = i then 0 else (hK.eigenvalues j)⁻¹) *
      diagonal (RCLike.ofReal ∘ hK.eigenvalues : ι → ℝ) =
      1 - diagonal (fun j ↦ if j = i then (1 : ℝ) else 0) := by
    rw [diagonal_mul_diagonal, ← diagonal_one', diagonal_sub]
    congr 1
    funext j
    by_cases hj : j = i
    · simp [hj]
    · have hn := abs_pos.mp (hc.trans_le (hgap j hj))
      simp [hj, hn]
  change U _ * K = _
  conv_lhs => rhs; rw [hK.spectral_theorem]
  rw [← map_mul U, hd, map_sub, map_one, conjugate_single_diagonal]

/-- On the complementary spectral gap event, the norm is at most the reciprocal
gap, regardless of the number of eigenvectors. -/
theorem posteriorReducedInverse_norm_le (hK : K.IsHermitian) (i : ι) {c : ℝ} (hc : 0 < c)
    (hgap : ∀ j, j ≠ i → c ≤ |hK.eigenvalues j|) :
    ‖posteriorReducedInverse hK i‖ ≤ 1 / c := by
  simp only [posteriorReducedInverse, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  by_cases hj : j = i
  · simp [hj, hc.le]
  · simpa [hj, Real.norm_eq_abs, one_div] using inv_anti₀ hc (hgap j hj)

end Papers.arxiv_2612_50207
