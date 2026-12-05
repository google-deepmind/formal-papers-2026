/-
Copyright (c) 2026 Muhammad Nadir Shah Khan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Muhammad Nadir Shah Khan
-/
module

/- Source paper attribution (adapted work):
Adapted from Muhammad Nadir Shah Khan's “A Lean-verified norm limit for a random
principal Fourier submatrix” (CC BY 4.0). The proof code is licensed under Apache 2.0.
Source: https://claude.ai/artifact/CGCA72AQ9DErRmjm2F6Jqw
Source license: https://creativecommons.org/licenses/by/4.0/
-/

public import Papers.fourier_ten_percent.FourierFreeModelScalarResolvent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Integrating the atomwise conditional expectations against their marginal
law recovers the vacuum trace, including for laws with zero-mass atoms. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierFreeModel
open Monoid.CoprodI
open scoped InnerProductSpace

variable {S : Type*} {G : S → Type*} [DecidableEq S] [∀ s, Monoid (G s)]
  [∀ s, DecidableEq (G s)] [∀ s, Fintype (G s)]

theorem atomProjection_sum (p : ∀ s, Mass (G s)) (s : S) :
    ∑ j, atomProjection p s j = 1 := by
  let L : (G s → ℂ) →ₗ[ℂ] Operator (Word G) :=
    { toFun := colorOperator p s
      map_add' := colorOperator_add p s
      map_smul' := colorOperator_smul p s }
  have hf : (∑ j : G s, Pi.single j (1:ℂ)) = (1 : G s → ℂ) := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  change ∑ j, L (Pi.single j 1) = _
  rw [← map_sum,hf]
  exact colorOperator_one p s

theorem conditionalValue_integral (p : ∀ s, Mass (G s)) (s : S)
    (X : Operator (Word G)) (hX : X ∈ reducedAlgebra p) :
    ∑ j, ((p s).val j:ℂ) * conditionalValue p s j X = vacuumMean X := by
  have atom (j : G s) : ((p s).val j:ℂ)*conditionalValue p s j X =
      vectorFunctional (atomProjection p s j * X) := by
    rw [conditionalValue_as_trace _ _ _ _ hX,vectorFunctional_mean]
    by_cases hj : (p s).val j = 0
    · simp only [hj,Complex.ofReal_zero,zero_mul]
      have hnorm := atomVector_norm_sq p s j
      rw [hj] at hnorm
      have hz : atomProjection p s j vacuum = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
      rw [← vectorFunctional_mean]
      change 0 = ⟪vacuum, atomProjection p s j (X vacuum)⟫_ℂ
      nth_rewrite 1 [← atomProjection_star p s j]
      rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
          hz,inner_zero_left]
    · have h : ((p s).val j:ℂ) ≠ 0 := by exact_mod_cast hj
      field_simp
  simp_rw [atom]
  rw [← map_sum,← Finset.sum_mul,atomProjection_sum,one_mul,vectorFunctional_mean]

variable {I : Type*} [Monoid I] [Fintype I] [DecidableEq I]

/-- The actual vacuum Cauchy transform equals the marginal Cauchy value at
the regular exterior parameter of two identical finite scalar factors. -/
theorem physical_scalar_cauchy (p : Mass I) (D : I → ℝ) (V : ℝ)
    (hV : ∀ j, D j < V)
    (stable : ∑ j, p.val j / (V - D j) ^ 2 < 2 * (scalarCauchy p D V) ^ 2) :
    vacuumMean (Ring.inverse (algebraMap ℂ _ ((scalarShift p D V : ℝ):ℂ) - scalarFreeSum p D)) =
      (scalarCauchy p D V : ℂ) := by
  let A : Operator (BinaryWord I) := algebraMap ℂ _ ((scalarShift p D V : ℝ):ℂ) - scalarFreeSum p D
  have hA : A ∈ reducedAlgebra (repeatedMass p) := by
    apply (reducedAlgebra _).sub_mem ((reducedAlgebra _).algebraMap_mem _)
    exact (reducedAlgebra _).add_mem (colorOperator_mem _ _ _) (colorOperator_mem _ _ _)
  change vacuumMean (Ring.inverse A) = _
  rw [← conditionalValue_integral (repeatedMass p) false _ (inverse_mem_reduced _ hA
    (scalar_free_isUnit p D hV stable))]
  unfold scalarCauchy
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : p.val j = 0
  · simp [repeatedMass,hj]
  · have pos := lt_of_le_of_ne (p.property.1 j) (Ne.symm hj)
    rw [physical_scalar_conditional p D V hV stable false j pos]
    simp [repeatedMass,div_eq_mul_inv]

end FourierFreeModel

end

end Papers.fourier_ten_percent
