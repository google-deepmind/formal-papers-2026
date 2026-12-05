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

public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith

/-! Faithfulness of a tracial vector state on the algebra of a cyclic
representation. The proof does not require the square root to be in the
algebra on which traciality is known. -/

namespace Papers.fourier_ten_percent

public section

namespace FourierVacuumFaithfulness

open ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A positive operator vanishes on a vector if its diagonal inner product
at that vector is zero. -/
theorem positive_kills {A : H →L[ℂ] H} (pos : A.IsPositive) (ξ : H)
    (zero : (⟪ξ, A ξ⟫_ℂ).re = 0) : A ξ = 0 := by
  obtain ⟨S,hS,_,hSq⟩ :=
    CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts
      pos.isSelfAdjoint pos.spectrumRestricts
  have square : star S * S = A := by rw [hS.star_eq, hSq]
  have normSq : ‖S ξ‖ ^ 2 = 0 := by
    rw [apply_norm_sq_eq_inner_adjoint_right]
    change (⟪ξ, (star S * S) ξ⟫_ℂ).re = 0
    rwa [square]
  have sz : S ξ = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖S ξ‖])
  rw [← square, mul_apply_eq_comp, sz, map_zero]

/-- Traciality of the vacuum functional gives equality of the forward and
adjoint vacuum norms. -/
theorem balanced_of_trace (B : StarSubalgebra ℂ (H →L[ℂ] H)) (ξ : H)
    (trace : ∀ X ∈ B, ∀ Y ∈ B, ⟪ξ, (X * Y) ξ⟫_ℂ = ⟪ξ, (Y * X) ξ⟫_ℂ) :
    ∀ X ∈ B, ‖X ξ‖ = ‖(star X) ξ‖ := by
  intro X hX
  have hh := congrArg (fun z : ℂ => RCLike.re z) (trace (star X) (B.star_mem' hX) X hX)
  have eq : ‖X ξ‖ ^ 2 = ‖(star X) ξ‖ ^ 2 := by
    rw [apply_norm_sq_eq_inner_adjoint_right,apply_norm_sq_eq_inner_adjoint_right]
    simpa only [← star_eq_adjoint, ContinuousLinearMap.coe_comp, Function.comp_apply,
      star_star, mul_apply_eq_comp] using hh
  nlinarith [norm_nonneg (X ξ),norm_nonneg ((star X) ξ)]

/-- A tracial vector state is faithful on an algebra if the vector is cyclic.
The hypothesis gives the density of the linear span of its orbit. -/
theorem faithful_of_cyclic (B : StarSubalgebra ℂ (H →L[ℂ] H)) (ξ : H)
    (trace : ∀ X ∈ B, ∀ Y ∈ B, ⟪ξ, (X * Y) ξ⟫_ℂ = ⟪ξ, (Y * X) ξ⟫_ℂ)
    (cyclic :
      (Submodule.span ℂ (Set.range (fun X : B => (X : H →L[ℂ] H) ξ))).topologicalClosure = ⊤)
    {A : H →L[ℂ] H} (member : A ∈ B) (pos : A.IsPositive) (nonzero : A ≠ 0) :
    0 < (⟪ξ, A ξ⟫_ℂ).re := by
  by_contra! fail
  have hξ : A ξ = 0 := positive_kills pos ξ (le_antisymm fail (by
    simpa only [RCLike.re_eq_complex_re] using pos.re_inner_nonneg_right ξ))
  have ker : Submodule.span ℂ (Set.range (fun X : B => (X : H →L[ℂ] H) ξ)) ≤
      LinearMap.ker A.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨X,rfl⟩
    change (A*(X : H →L[ℂ] H)) ξ = 0
    apply norm_eq_zero.mp
    rw [balanced_of_trace B ξ trace _ (B.mul_mem member X.property),star_mul,
      pos.isSelfAdjoint.star_eq, mul_apply_eq_comp, hξ,map_zero,norm_zero]
  have closed := Submodule.topologicalClosure_minimal _ ker (isClosed_ker A)
  rw [cyclic] at closed
  apply nonzero
  ext v
  exact closed (Submodule.mem_top : v ∈ (⊤ : Submodule ℂ H))

end FourierVacuumFaithfulness

end

end Papers.fourier_ten_percent
