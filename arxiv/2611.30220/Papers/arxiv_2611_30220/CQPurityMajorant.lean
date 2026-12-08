/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.PurityMajorant
public import Papers.arxiv_2611_30220.SpatialSignBlockDiagonal
import all Papers.arxiv_2611_30220.MatrixStrongConcavity

/-! Appendix C's explicit majorant for the joint and average matrices of a CQ state. -/
public section
noncomputable section
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder
namespace Papers.arxiv_2611_30220.AncillaLimit
open Papers.arxiv_2611_30220.DeterminantComparison Papers.arxiv_2611_30220.ConditionalContinuity
open Papers.arxiv_2611_30220.StrongConcavity
open Representations

/-- The reciprocal determinant for a state tensored with a uniform ancilla of dimension `k + 1`. -/
@[expose] def replicatedDet {D : Type*} [Fintype D] [DecidableEq D]
    (M : Matrix D D ℂ) (k : ℕ) (t : ℝ) :=
  (reciprocalDet (t / (k+1 : ℕ)) M)^(k+1)

private theorem factor_eq_det {D : Type*} [Fintype D] [DecidableEq D]
    {M : Matrix D D ℂ} (hM : M.PosSemidef) (k : ℕ) (t : ℝ) :
    replicatedFactor hM.isHermitian.eigenvalues k t = replicatedDet M k t := by
  unfold replicatedDet
  rw [reciprocalDet_spectral hM.isHermitian]
  unfold ClassicalSSA.kernel ClassicalSSA.factor replicatedFactor
  rw [Finset.prod_inv_distrib]
  congr 2
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  ring

/-- The bound with coefficient Tr((∑ₓAₓ)²)/2 for every normalized family
of PSD blocks, including singular or null blocks. The ancilla has dimension k+1. -/
theorem cq_purity_majorant {X D : Type*} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    (A : X → Matrix D D ℂ) (hA : ∀ x, (A x).PosSemidef)
    (htr : (∑ x, A x).trace = 1) {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) :
    let M := ∑ x, A x
    let Δ := ((k+1 : ℕ):ℝ) * (replicatedDet M k t - replicatedDet (blockDiagonal A) k t)/t^2
    0 ≤ Δ ∧ Δ ≤ (M*M).trace.re/2 * (1/(1+t/2)^2) := by
  have hM : (∑ x, A x).PosSemidef := (Finset.sum_nonneg fun x _ ↦ (hA x).nonneg).posSemidef
  have hR := blocks_posSemidef A hA
  have hr : (blockDiagonal A).trace = 1 := by
    simpa only [Matrix.trace_blockDiagonal,Matrix.trace_sum] using htr
  obtain ⟨hw,sw⟩ := spectral_prob hM htr
  obtain ⟨hv,sv⟩ := spectral_prob hR hr
  have hs : 0 ≤ t/(k+1 : ℕ) := by positivity
  have h := reciprocalDet_blocks_le_sum A hA hs
  have hp : 0 ≤ reciprocalDet (t/(k+1 : ℕ)) (blockDiagonal A) := by
    rw [reciprocalDet_spectral hR.isHermitian]
    exact Finset.prod_nonneg (fun i _ ↦ (ClassicalSSA.factor_pos hs (hv i)).le)
  have ho := pow_le_pow_left₀ hp h (k+1)
  change replicatedDet (blockDiagonal A) k t ≤ replicatedDet (∑ x,A x) k t at ho
  rw [← factor_eq_det hR, ← factor_eq_det hM] at ho
  have result := purity_majorant_spectral _ _ hw hv sw sv hk ht ho
  rw [factor_eq_det hR, factor_eq_det hM] at result
  have he := hs_spectrum hM.isHermitian
  simp only [hsSquared, hM.isHermitian.eq, energy] at he
  simpa only [he] using result

end Papers.arxiv_2611_30220.AncillaLimit
