/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.TraceCorrection
import Mathlib.Tactic

/-! # Operator norm bounds for the normalized block traces in Appendix B.1 -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix WithLp
open scoped Matrix.Norms.L2Operator

variable {p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "M" => Matrix I I ℝ
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- Projection onto either view of the joint Gram matrix. -/
def viewProjection (i : Fin 2) : M :=
  diagonal (Sum.elim (fun _ ↦ if i = 0 then 1 else 0) (fun _ ↦ if i = 1 then 1 else 0))

theorem viewProjection_opNorm_le (i : Fin 2) : ‖viewProjection (p := p) (q := q) i‖ ≤ 1 := by
  rw [viewProjection, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  rintro (a|b) <;> fin_cases i <;> simp

theorem projected_trace_entry (n : ℕ) (R S : M) (i j : Fin 2) :
    normalizedTraceMatrix n R S i j =
      (n : ℝ)⁻¹ * trace (viewProjection i * R * viewProjection j * S) := by
  have mask (a b : I) : (viewProjection i * R * viewProjection j : M) a b =
      (Sum.elim (fun _ ↦ if i = 0 then 1 else 0) (fun _ ↦ if i = 1 then 1 else 0) a * R a b) *
      Sum.elim (fun _ ↦ if j = 0 then 1 else 0) (fun _ ↦ if j = 1 then 1 else 0) b := by
    simp [viewProjection, mul_diagonal, diagonal_mul]
  change _ = (n : ℝ)⁻¹ * ∑ a, ∑ b, (viewProjection i * R * viewProjection j : M) a b * S b a
  simp_rw [mask]
  fin_cases i <;> fin_cases j <;>
    simp [normalizedTraceMatrix, trace, Matrix.mul_apply, Fintype.sum_sum_type,
      toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂]

private theorem trace_abs_le_card_opNorm (A : M) : |trace A| ≤ ((p : ℝ) + q)*‖A‖ := by
  have hd (i : I) : |A i i| ≤ ‖A‖ := by
    let e := EuclideanSpace.single i (1 : ℝ)
    let z := toLp 2 (A *ᵥ ofLp e)
    have h₁ : |z i| ≤ ‖z‖ := PiLp.norm_apply_le z i
    have h₂ : ‖z‖ ≤ ‖A‖*‖e‖ := A.l2_opNorm_mulVec e
    simpa [e, z, EuclideanSpace.single, PiLp.ofLp_single, PiLp.norm_single] using h₁.trans h₂
  calc
    _ ≤ ∑ i, |A i i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : I, ‖A‖ := Finset.sum_le_sum (fun i _ ↦ hd i)
    _ = _ := by simp

/-- Every block trace is normalized by n and bounded by the joint dimension times
the operator norm of each of its two factors. -/
theorem normalizedTraceMatrix_entry_le (n : ℕ) (R S : M) (i j : Fin 2) :
    |normalizedTraceMatrix n R S i j| ≤ (((p : ℝ) + q)/n)*‖S‖*‖R‖ := by
  let A := viewProjection (p := p) (q := q) i
  let B := viewProjection (p := p) (q := q) j
  have ha : ‖A*R‖ ≤ ‖R‖ := by
    simpa only [one_mul] using (l2_opNorm_mul A R).trans
      (mul_le_mul_of_nonneg_right (viewProjection_opNorm_le i) (norm_nonneg R))
  have hb : ‖A*R*B‖ ≤ ‖R‖ := by
    simpa only [mul_one] using (l2_opNorm_mul (A*R) B).trans
      (mul_le_mul ha (viewProjection_opNorm_le j) (norm_nonneg _) (norm_nonneg R))
  have hs := (l2_opNorm_mul (A*R*B) S).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg S))
  have ht := (trace_abs_le_card_opNorm (A*R*B*S)).trans
    (mul_le_mul_of_nonneg_left hs (by positivity))
  rw [projected_trace_entry, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹)]
  exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (n : ℝ)⁻¹)).trans_eq (by ring)

/-- Subtracting the reduced inverses subtracts the four normalized block traces. -/
theorem normalizedTraceMatrix_sub (n : ℕ) (R R' S : M) :
    normalizedTraceMatrix n (R-R') S = normalizedTraceMatrix n R S - normalizedTraceMatrix n R' S := by
  ext i j
  simp only [Matrix.sub_apply, projected_trace_entry, Matrix.sub_mul,
    trace_sub, mul_sub]

/-- Entrywise perturbation of the normalized trace matrix at fixed sample Gram matrix. -/
theorem normalizedTraceMatrix_sub_entry_le (n : ℕ) (R R' S : M) (i j : Fin 2) :
    |(normalizedTraceMatrix n R S - normalizedTraceMatrix n R' S) i j| ≤
      (((p : ℝ) + q)/n)*‖S‖*‖R-R'‖ := by
  rw [← normalizedTraceMatrix_sub]
  exact normalizedTraceMatrix_entry_le n _ S i j

theorem two_opNorm_le_of_entries (A : Two) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i j, |A i j| ≤ c) : ‖A‖ ≤ 2*c := by
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hr (i : Fin 2) : ((A *ᵥ ofLp v) i)^2 ≤ (2*c^2)*‖v‖^2 := by
    have hh : (∑ j, (A i j)^2) ≤ 2*c^2 := by
      calc
        _ ≤ ∑ _ : Fin 2, c^2 := Finset.sum_le_sum fun j _ ↦ by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i j) 2
        _ = _ := by simp
    apply (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) (ofLp v)).trans
    simpa only [EuclideanSpace.real_norm_sq_eq] using mul_le_mul_of_nonneg_right hh (sq_nonneg ‖v‖)
  change ‖toLp 2 (A *ᵥ ofLp v)‖ ≤ (2*c)*‖v‖
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _ : Fin 2, (2*c^2)*‖v‖^2 := Finset.sum_le_sum (fun i _ ↦ hr i)
    _ = _ := by simp; ring

/-- Operator norm of the normalized block traces, uniformly in both view dimensions
when (p+q)/n is bounded. -/
theorem normalizedTraceMatrix_opNorm_le (n : ℕ) (R S : M) :
    ‖normalizedTraceMatrix n R S‖ ≤ (2*(((p : ℝ)+q)/n))*‖S‖*‖R‖ := by
  exact (two_opNorm_le_of_entries _ (by positivity) (normalizedTraceMatrix_entry_le n R S)).trans_eq
    (by ring)

/-- Operator norm perturbation of the full two-by-two trace matrix. -/
theorem normalizedTraceMatrix_sub_opNorm_le (n : ℕ) (R R' S : M) :
    ‖normalizedTraceMatrix n R S - normalizedTraceMatrix n R' S‖ ≤
      (2*(((p : ℝ)+q)/n))*‖S‖*‖R-R'‖ := by
  rw [← normalizedTraceMatrix_sub]
  exact normalizedTraceMatrix_opNorm_le n _ S

end Papers.arxiv_2612_50207
