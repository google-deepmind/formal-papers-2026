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

public import Papers.fourier_ten_percent.FourierFreeModelClosure
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Ring

/-! Conditional expectations onto the finite marginal color factors. Each
positive-mass color determines a normalized vector state, so its norm bound
is independent of how small that color's probability is. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierFreeModel
open Monoid.CoprodI ContinuousLinearMap Finset
open scoped InnerProductSpace ComplexConjugate

variable {S : Type*} {G : S → Type*} [DecidableEq S] [∀ s, Monoid (G s)]
  [∀ s, DecidableEq (G s)] [∀ s, Fintype (G s)]

/-- Indicator projection for a single color of a specified factor. -/
def atomProjection (p : ∀ s, Mass (G s)) (s : S) (j : G s) : Operator (Word G) :=
  colorOperator p s (Pi.single j 1)

theorem atomProjection_star (p : ∀ s, Mass (G s)) (s : S) (j : G s) :
    star (atomProjection p s j) = atomProjection p s j := by
  rw [atomProjection, colorOperator_star]
  congr 1
  ext k
  by_cases hk : k = j <;> simp [Pi.single_apply, hk]

theorem atomProjection_sq (p : ∀ s, Mass (G s)) (s : S) (j : G s) :
    atomProjection p s j * atomProjection p s j = atomProjection p s j := by
  rw [atomProjection, ← colorOperator_mul]
  congr 1
  ext k
  by_cases hk : k = j <;> simp [Pi.single_apply, hk]

theorem atomProjection_mean (p : ∀ s, Mass (G s)) (s : S) (j : G s) :
    vacuumMean (atomProjection p s j) = ((p s).val j : ℂ) := by
  simp [atomProjection, colorOperator_mean, Pi.single_apply, mul_ite]

omit [∀ s, Fintype (G s)] in
private theorem vacuum_sandwich (P X : Operator (Word G)) :
    ⟪P vacuum, X (P vacuum)⟫_ℂ = vacuumMean (star P * X * P) := by
  rw [← vectorFunctional_mean]
  change _ = ⟪vacuum, (star P) (X (P vacuum))⟫_ℂ
  rw [star_eq_adjoint, adjoint_inner_right]

theorem atomVector_norm_sq (p : ∀ s, Mass (G s)) (s : S) (j : G s) :
    ‖atomProjection p s j vacuum‖ ^ 2 = (p s).val j := by
  have h := vacuum_sandwich (atomProjection p s j) 1
  rw [atomProjection_star, mul_one, atomProjection_sq, atomProjection_mean] at h
  simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using congrArg Complex.re h

/-- The value of the factor conditional expectation at a color atom. -/
def conditionalValue (p : ∀ s, Mass (G s)) (s : S) (j : G s) :
    Operator (Word G) →L[ℂ] ℂ :=
  let v := atomProjection p s j vacuum
  ((p s).val j : ℂ)⁻¹ • ((innerSL ℂ v).comp (ContinuousLinearMap.apply ℂ _ v))

theorem conditionalValue_apply (p : ∀ s, Mass (G s)) (s : S) (j : G s)
    (X : Operator (Word G)) :
    conditionalValue p s j X =
      ⟪atomProjection p s j vacuum, X (atomProjection p s j vacuum)⟫_ℂ / (p s).val j := by
  simp [conditionalValue, div_eq_inv_mul]

/-- Pointwise contractivity has no reciprocal-mass loss. -/
theorem conditionalValue_norm_le (p : ∀ s, Mass (G s)) (s : S) (j : G s)
    (X : Operator (Word G)) : ‖conditionalValue p s j X‖ ≤ ‖X‖ := by
  rw [conditionalValue_apply, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ((p s).property.1 j)]
  by_cases hp : (p s).val j = 0
  · simp [hp]
  apply (div_le_iff₀ (lt_of_le_of_ne ((p s).property.1 j) (Ne.symm hp))).mpr
  let v := atomProjection p s j vacuum
  calc
    ‖⟪v,X v⟫_ℂ‖ ≤ ‖v‖ * ‖X v‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖X‖ * ‖v‖) := mul_le_mul_of_nonneg_left (X.le_opNorm _) (norm_nonneg _)
    _ = ‖X‖ * (p s).val j := by
      rw [← atomVector_norm_sq p s j]
      dsimp [v]
      ring

/-- On the reduced algebra, the normalized vector state is the tracial
moment against the atom projection, divided by its mass. -/
theorem conditionalValue_as_trace (p : ∀ s, Mass (G s)) (s : S) (j : G s)
    (X : Operator (Word G)) (hX : X ∈ reducedAlgebra p) :
    conditionalValue p s j X = vacuumMean (atomProjection p s j * X) / (p s).val j := by
  rw [conditionalValue_apply, vacuum_sandwich, atomProjection_star]
  have hP : atomProjection p s j ∈ reducedAlgebra p := colorOperator_mem _ _ _
  rw [reducedAlgebra_trace p _ ((reducedAlgebra p).mul_mem hP hX) _ hP, ← mul_assoc,
    atomProjection_sq]

/-- On its own factor the conditional expectation recovers the original
observable at every positive-mass color. -/
theorem conditionalValue_color (p : ∀ s, Mass (G s)) (s : S) (j : G s)
    (hj : 0 < (p s).val j) (f : G s → ℂ) :
    conditionalValue p s j (colorOperator p s f) = f j := by
  rw [conditionalValue_as_trace _ _ _ _ (colorOperator_mem _ _ _), atomProjection,
    ← colorOperator_mul, colorOperator_mean]
  simp [Pi.single_apply, ite_mul, mul_ite, hj.ne', mul_div_cancel_left₀]

/-- Every centered alternating color word involving another factor has
conditional value zero at each observation color. -/
theorem conditionalValue_reduced (p : ∀ s, Mass (G s)) (s : S) (j : G s)
    (w : List (Color G)) (hw : Reduced (colorLetters p w))
    (other : ∃ t ∈ w.map Sigma.fst, t ≠ s) :
    conditionalValue p s j (colorWord p w) = 0 := by
  have mem : colorWord p w ∈ reducedAlgebra p := by
    unfold colorWord
    apply (reducedAlgebra p).list_prod_mem
    intro x hx
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    exact colorOperator_mem _ _ _
  rw [conditionalValue_as_trace _ _ _ _ mem, ← wordOperator_colorLetters]
  have htags : (colorLetters p w).map Sigma.fst = w.map Sigma.fst := by
    simp [colorLetters, List.map_map, Function.comp_def]
  obtain ⟨t,ht,hts⟩ := other
  have hz := (mixed_block_reduced_zero s (colorMatrix (p s) (Pi.single j 1))
    (colorLetters p w) hw (by rw [htags]; intro he; simp [he] at ht)
    (by rw [htags]; intro he; exact hts (by simpa [he] using ht))).1
  rw [show vacuumMean (atomProjection p s j * wordOperator (colorLetters p w)) = 0 from hz,
    zero_div]

end FourierFreeModel

end

end Papers.fourier_ten_percent
