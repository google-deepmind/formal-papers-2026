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

public import Papers.fourier_ten_percent.FourierFreeModelConditional
public import Papers.fourier_ten_percent.RandomColorSpectralWindow
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Tactic.FunProp

/-! Spectral polynomial tests in the free Hilbert-space model. Uniform
approximation on the spectrum controls each color with the same constants. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierFreeModel
open Monoid.CoprodI RandomColorSpectralWindow

/-- The real continuous functional calculus for operators with their pointwise real scalar
action. The C⋆-algebra calculus uses the same action through complex scalars. -/
instance {W : Type*} : IsometricContinuousFunctionalCalculus ℝ (Operator W) IsSelfAdjoint := by
  let B : Algebra ℝ (Operator W) := (NormedAlgebra.complexToReal (A := Operator W)).toAlgebra
  have h : (inferInstance : Algebra ℝ (Operator W)) = B := by
    apply Algebra.algebra_ext
    intro r
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext w
    change r • x w = (r : ℂ) * x w
    exact Complex.real_smul
  let P (inst : Algebra ℝ (Operator W)) :=
    @IsometricContinuousFunctionalCalculus ℝ (Operator W) IsSelfAdjoint _ _ _ _ _ _ _ _ inst
  exact (congrArg P h).mpr IsSelfAdjoint.instIsometricContinuousFunctionalCalculus

variable {S : Type*} {G : S → Type*} [DecidableEq S] [∀ s, Monoid (G s)]
  [∀ s, DecidableEq (G s)] [∀ s, Fintype (G s)]

theorem conditional_cutoff (p : ∀ s, Mass (G s)) (s : S) (j : G s)
    (A : Operator (Word G)) {K a g : ℝ} (ha : 0 ≤ a) (hag : a < g) (hgK : g ≤ K)
    (bounds : ∀ x ∈ spectrum ℝ A, g ≤ |x| ∧ |x| ≤ K) (m : ℕ) :
    ‖conditionalValue p s j (cfc (fun x : ℝ => (cutoff K a x)^m) A)‖ ≤ (cutoff K a g)^m := by
  apply (conditionalValue_norm_le _ _ _ _).trans
  apply norm_cfc_le (pow_nonneg (cutoff_nonneg ha (hag.trans_le hgK)
    (by simpa [abs_of_nonneg (ha.trans hag.le)] using hgK)) _)
  intro x hx
  obtain ⟨h₁,h₂⟩ := bounds x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (cutoff_nonneg ha (hag.trans_le hgK) h₂) _)]
  exact (outer_decay ha hag hgK h₂ h₁ m).1

/-- The inverse-test error on a spectral gap transfers to the conditional
value of the actual inverse of the pencil, uniformly in the color mass. -/
theorem conditional_inverseTest (p : ∀ s, Mass (G s)) (s : S) (j : G s)
    (A : Operator (Word G)) (hA : IsSelfAdjoint A) {K g : ℝ} (hg : 0 < g) (hgK : g ≤ K)
    (bounds : ∀ x ∈ spectrum ℝ A, g ≤ |x| ∧ |x| ≤ K) (m : ℕ) :
    ‖conditionalValue p s j (cfc (fun x : ℝ => inverseTest K x m) A) +
      conditionalValue p s j (Ring.inverse A)‖ ≤ (1-g^2/K^2)^m / g := by
  let f := fun x : ℝ => inverseTest K x m
  have hc : Continuous f := by
    dsimp [f,inverseTest]
    fun_prop
  have nonzero : ∀ x ∈ spectrum ℝ A, x ≠ 0 := fun x hx =>
    abs_ne_zero.mp (hg.trans_le (bounds x hx).1).ne'
  have inv : cfc (fun x : ℝ => x⁻¹) A = Ring.inverse A := by
    exact (cfc_inv (id : ℝ → ℝ) A nonzero continuousOn_id hA).trans
      (congrArg Ring.inverse (cfc_id ℝ A hA))
  have add : cfc (fun x : ℝ => f x+x⁻¹) A = cfc f A + Ring.inverse A := by
    rw [cfc_add A f (fun x : ℝ => x⁻¹) hc.continuousOn (continuousOn_id.inv₀ nonzero),inv]
  rw [← map_add,← add]
  apply (conditionalValue_norm_le _ _ _ _).trans
  have sqle : g^2 ≤ K^2 := pow_le_pow_left₀ hg.le hgK 2
  have rat : 0 ≤ 1 - g^2/K^2 := sub_nonneg.mpr
    ((div_le_one (sq_pos_of_pos (hg.trans_le hgK))).mpr sqle)
  apply norm_cfc_le (div_nonneg (pow_nonneg rat _) hg.le)
  intro x hx
  simpa [f,one_div,Real.norm_eq_abs] using
    inverseTest_error hg hgK (bounds x hx).1 (bounds x hx).2 m

end FourierFreeModel

end

end Papers.fourier_ten_percent
