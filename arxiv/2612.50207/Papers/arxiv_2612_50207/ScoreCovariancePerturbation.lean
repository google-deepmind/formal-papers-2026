/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.NormalizedTraceBounds
public import Papers.arxiv_2612_50207.RankOneProjector
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic

/-! # Perturbation of score covariances through the coefficient outer product -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix WithLp
open scoped Matrix.Norms.L2Operator

private theorem abs_diag_le {d : Type*} [Fintype d] [DecidableEq d] (A : Matrix d d ℝ) (i : d) :
    |A i i| ≤ ‖A‖ := by
  let e := EuclideanSpace.single i (1 : ℝ)
  let z := toLp 2 (A *ᵥ ofLp e)
  have h₁ : |z i| ≤ ‖z‖ := PiLp.norm_apply_le z i
  have h₂ : ‖z‖ ≤ ‖A‖ * ‖e‖ := A.l2_opNorm_mulVec e
  simpa [e, z, EuclideanSpace.single, PiLp.ofLp_single, PiLp.norm_single] using h₁.trans h₂

/-- Each nonzero eigenvalue of a symmetric trace weight contributes at most
the product of the two operator norms. -/
theorem abs_trace_mul_le_rank_opNorm {d : Type*} [Fintype d] [DecidableEq d]
    (R S : Matrix d d ℝ) (hR : R.IsHermitian) :
    |trace (R*S)| ≤ R.rank * ‖R‖ * ‖S‖ := by
  classical
  let U := hR.eigenvectorUnitary
  let C : Matrix d d ℝ := (↑(star U) : Matrix d d ℝ) * S * (↑U : Matrix d d ℝ)
  let D := diagonal hR.eigenvalues
  have hC : ‖C‖ = ‖S‖ := by
    simp only [C, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  have hdiag : R = (↑U : Matrix d d ℝ) * D * (↑(star U) : Matrix d d ℝ) := by
    simpa only [U, D, Unitary.conjStarAlgAut_apply, Unitary.coe_star,
      RCLike.ofReal_real_eq_id, Function.id_comp] using hR.spectral_theorem
  have htr : trace (R*S) = ∑ i, hR.eigenvalues i * C i i := by
    calc
      trace (R*S) = trace (((↑U : Matrix d d ℝ)*D*(↑(star U) : Matrix d d ℝ))*S) :=
        congrArg (fun T ↦ trace (T*S)) hdiag
      _ = trace (D*C) := by
        rw [Matrix.mul_assoc ((↑U : Matrix d d ℝ)*D), trace_mul_cycle, trace_mul_comm _ D]
      _ = _ := by simp [D, trace, diagonal_mul]
  let J := Finset.univ.filter (fun i ↦ hR.eigenvalues i ≠ 0)
  have hsum : (∑ i, hR.eigenvalues i * C i i) = ∑ i ∈ J, hR.eigenvalues i * C i i := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hi
    simp at hi
    simp [hi]
  have hrank : J.card = R.rank := by rw [hR.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  rw [htr, hsum]
  calc
    _ ≤ ∑ i ∈ J, |hR.eigenvalues i * C i i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ J, ‖R‖*‖S‖ := by
      apply Finset.sum_le_sum
      intro i _
      let : Nonempty d := ⟨i⟩
      have hev : |hR.eigenvalues i| ≤ ‖R‖ := spectrum.norm_le_norm_of_mem
        (hR.eigenvalues_mem_spectrum_real i)
      rw [abs_mul]
      exact mul_le_mul hev ((abs_diag_le C i).trans_eq hC) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp [hrank, mul_assoc]

variable {p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "M" => Matrix I I ℝ

/-- The divisor-one block traces of the coefficient outer product give the covariance
of the two scores for any symmetric joint covariance. -/
theorem scoreCovariance_eq_outer_trace (S : M) (hS : S.IsHermitian) (w : I → ℝ) :
    scoreCovariance S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₂ (w ∘ Sum.inl) (w ∘ Sum.inr) =
      normalizedTraceMatrix 1 (unitVectorProjector w) S := by
  let a := w ∘ Sum.inl
  let b := w ∘ Sum.inr
  have ht {m k : Type} [Fintype m] [Fintype k] (u : m → ℝ) (v : k → ℝ)
      (A : Matrix k m ℝ) : trace (vecMulVec u v * A) = v ⬝ᵥ (A *ᵥ u) := by
    rw [trace_mul_comm, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  have hxy : S.toBlocks₂₁ = S.toBlocks₁₂ᵀ := by
    ext i j
    exact (hS.apply (Sum.inr i) (Sum.inl j)).symm
  have h₁ : (unitVectorProjector w).toBlocks₁₁ = vecMulVec a a := rfl
  have h₂ : (unitVectorProjector w).toBlocks₁₂ = vecMulVec a b := rfl
  have h₃ : (unitVectorProjector w).toBlocks₂₁ = vecMulVec b a := rfl
  have h₄ : (unitVectorProjector w).toBlocks₂₂ = vecMulVec b b := rfl
  simp [normalizedTraceMatrix, scoreCovariance, h₁, h₂, h₃, h₄, ht, hxy,
    dotProduct_transpose_mulVec, a, b]

/-- Changing the fitted joint coefficient changes the score covariance by at most
four times the covariance norm times the change in its unnormalized outer product. -/
theorem scoreCovariance_sub_opNorm_le_outer (S : M) (hS : S.IsHermitian) (u v : I → ℝ) :
    ‖scoreCovariance S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₂ (u ∘ Sum.inl) (u ∘ Sum.inr) -
      scoreCovariance S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₂ (v ∘ Sum.inl) (v ∘ Sum.inr)‖ ≤
      (4*‖S‖)*‖unitVectorProjector u-unitVectorProjector v‖ := by
  let R := unitVectorProjector u - unitVectorProjector v
  have hR : R.IsHermitian := (unitVectorProjector_isHermitian u).sub
    (unitVectorProjector_isHermitian v)
  have hr : (R.rank : ℝ) ≤ 2 := by exact_mod_cast rank_unitVectorProjector_sub_le_two u v
  rw [scoreCovariance_eq_outer_trace S hS u, scoreCovariance_eq_outer_trace S hS v,
    ← normalizedTraceMatrix_sub]
  suffices hh : ∀ i j : Fin 2, |normalizedTraceMatrix 1 R S i j| ≤ 2*‖R‖*‖S‖ by
    exact (two_opNorm_le_of_entries _ (by positivity) hh).trans_eq (by dsimp [R]; ring)
  intro i j
  let A := viewProjection (p := p) (q := q) i
  let B := viewProjection (p := p) (q := q) j
  have hc : ‖B*S*A‖ ≤ ‖S‖ := by
    have hb : ‖B*S‖ ≤ ‖S‖ := by
      simpa only [one_mul] using (l2_opNorm_mul B S).trans
        (mul_le_mul_of_nonneg_right (viewProjection_opNorm_le j) (norm_nonneg S))
    simpa only [mul_one] using (l2_opNorm_mul (B*S) A).trans
      (mul_le_mul hb (viewProjection_opNorm_le i) (norm_nonneg _) (norm_nonneg S))
  have ht : trace (A*R*B*S) = trace (R*(B*S*A)) := by
    rw [Matrix.mul_assoc (A*R) B S, trace_mul_cycle, trace_mul_comm _ R]
  rw [projected_trace_entry]
  simp only [Nat.cast_one, inv_one, one_mul]
  change |trace (A*R*B*S)| ≤ _
  rw [ht]
  exact (abs_trace_mul_le_rank_opNorm R _ hR).trans
    (mul_le_mul (mul_le_mul_of_nonneg_right hr (norm_nonneg R)) hc (norm_nonneg _) (by positivity))

end Papers.arxiv_2612_50207
