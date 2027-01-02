/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.NormalizedTraceBounds
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-! # Trace bounds for a finite-rank change in a complex resolvent -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator

variable {p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "M" => Matrix I I ℂ

/-- The two view projections acting on complex vectors. -/
noncomputable def complexViewProjection (i : Fin 2) : M :=
  (viewProjection i).map Complex.ofReal

/-- The four projected traces with the original divisor, before taking real parts. -/
noncomputable def complexNormalizedTraceMatrix (n : ℕ) (R S : M) :
    Matrix (Fin 2) (Fin 2) ℂ := fun i j ↦
  (n : ℂ)⁻¹ * (complexViewProjection i * R * complexViewProjection j * S).trace

/-- Subtracting two resolvents commutes with taking the normalized trace matrix. -/
theorem complexNormalizedTraceMatrix_sub (n : ℕ) (R R' S : M) :
    complexNormalizedTraceMatrix n (R-R') S =
      complexNormalizedTraceMatrix n R S - complexNormalizedTraceMatrix n R' S := by
  ext i j
  simp [complexNormalizedTraceMatrix, Matrix.sub_mul, mul_sub]

theorem complexViewProjection_opNorm_le (i : Fin 2) :
    ‖complexViewProjection (p := p) (q := q) i‖ ≤ 1 := by
  have heq : complexViewProjection (p := p) (q := q) i =
      diagonal (Sum.elim (fun _ ↦ if i = 0 then (1:ℂ) else 0)
        (fun _ ↦ if i = 1 then (1:ℂ) else 0)) := by
    ext a b
    by_cases hab : a = b
    · subst b; cases a <;> fin_cases i <;> simp [complexViewProjection, viewProjection]
    · simp [complexViewProjection, viewProjection, diagonal_apply_ne _ hab]
  rw [heq, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  rintro (a|b) <;> fin_cases i <;> simp

private theorem trace_range_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (T : E →L[ℂ] E) :
    ‖LinearMap.trace ℂ E T.toLinearMap‖ ≤
      (Module.finrank ℂ (LinearMap.range T.toLinearMap) : ℝ) * ‖T‖ := by
  classical
  let V := LinearMap.range T.toLinearMap
  let G := T.toLinearMap.rangeRestrict
  let H := V.subtype
  let b := stdOrthonormalBasis ℂ V
  have htr : LinearMap.trace ℂ E T.toLinearMap = LinearMap.trace ℂ V (G ∘ₗ H) :=
    LinearMap.trace_comp_comm' G H
  have hexp : LinearMap.trace ℂ V (G ∘ₗ H) = ∑ i, ⟪b i, (G ∘ₗ H) (b i)⟫_ℂ := by
    rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis]
    apply Fintype.sum_congr
    intro i
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply,
      b.repr_apply_apply]
  have hterm i : ‖⟪b i, (G ∘ₗ H) (b i)⟫_ℂ‖ ≤ ‖T‖ := by
    apply (norm_inner_le_norm ..).trans
    rw [b.norm_eq_one, one_mul]
    change ‖T (b i : E)‖ ≤ ‖T‖
    simpa only [Submodule.norm_coe, b.norm_eq_one, mul_one] using T.le_opNorm (b i : E)
  rw [htr, hexp]
  exact (norm_sum_le ..).trans ((Finset.sum_le_sum (fun i _ ↦ hterm i)).trans_eq (by simp [V]))

/-- A complex matrix has absolute trace at most its rank times its operator norm. -/
theorem complex_trace_norm_le_rank_mul_opNorm {J : Type*} [Fintype J] [DecidableEq J]
    (D : Matrix J J ℂ) : ‖D.trace‖ ≤ (D.rank : ℝ)*‖D‖ := by
  let b := (EuclideanSpace.basisFun J ℂ).toBasis
  let T := (Matrix.toLin b b D).toContinuousLinearMap
  have htrace : LinearMap.trace ℂ _ T.toLinearMap = D.trace := D.trace_toLin_eq b
  have hrank : D.rank = Module.finrank ℂ (LinearMap.range T.toLinearMap) :=
    D.rank_eq_finrank_range_toLin b b
  have hnorm : ‖D‖ = ‖T‖ := rfl
  rw [← htrace, hrank, hnorm]
  exact trace_range_bound T

/-- Left and right contractions preserve the trace bound with the rank of the change. -/
theorem complex_projected_trace_norm_le {J : Type*} [Fintype J] [DecidableEq J]
    (U D V S : Matrix J J ℂ) (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1) :
    ‖(U*D*V*S).trace‖ ≤ (D.rank : ℝ)*‖D‖*‖S‖ := by
  have hr : (U*D*V*S).rank ≤ D.rank :=
    (rank_mul_le_left ..).trans ((rank_mul_le_left ..).trans (rank_mul_le_right ..))
  have hUD : ‖U*D‖ ≤ ‖D‖ := by
    simpa only [one_mul] using (l2_opNorm_mul U D).trans
      (mul_le_mul_of_nonneg_right hU (norm_nonneg D))
  have hUDV : ‖U*D*V‖ ≤ ‖D‖ := by
    simpa only [mul_one] using (l2_opNorm_mul (U*D) V).trans
      (mul_le_mul hUD hV (norm_nonneg _) (norm_nonneg _))
  have hprod := (l2_opNorm_mul (U*D*V) S).trans (mul_le_mul_of_nonneg_right hUDV (norm_nonneg S))
  rw [mul_assoc (D.rank : ℝ)]
  exact (complex_trace_norm_le_rank_mul_opNorm _).trans
    (mul_le_mul (by exact_mod_cast hr) hprod (norm_nonneg _) (Nat.cast_nonneg _))

theorem complexNormalizedTraceMatrix_entry_le (n : ℕ) (D S : M) (i j : Fin 2) :
    ‖complexNormalizedTraceMatrix n D S i j‖ ≤ ((D.rank : ℝ)/n)*‖D‖*‖S‖ := by
  have h := complex_projected_trace_norm_le (complexViewProjection i) D (complexViewProjection j) S
    (complexViewProjection_opNorm_le i) (complexViewProjection_opNorm_le j)
  calc
    _ = (n:ℝ)⁻¹ * ‖(complexViewProjection i * D * complexViewProjection j * S).trace‖ := by
      simp [complexNormalizedTraceMatrix]
    _ ≤ _ := (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (n:ℝ)⁻¹)).trans_eq (by ring)

/-- The real part of the normalized trace matrix has operator norm at most twice
the uniform entry bound. -/
theorem complexNormalizedTraceMatrix_real_opNorm_le (n : ℕ) (D S : M) :
    ‖(complexNormalizedTraceMatrix n D S).map Complex.re‖ ≤ 2*(((D.rank : ℝ)/n)*‖D‖*‖S‖) := by
  exact two_opNorm_le_of_entries _ (by positivity) fun i j ↦
    (Complex.abs_re_le_norm _).trans (complexNormalizedTraceMatrix_entry_le n D S i j)

end Papers.arxiv_2612_50207
