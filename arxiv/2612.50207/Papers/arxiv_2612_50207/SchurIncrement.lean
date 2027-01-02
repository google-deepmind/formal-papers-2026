/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! # Integrating a lower bound on the derivative in the Löwner order -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix Set
open scoped MatrixOrder Matrix.Norms.Elementwise
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- A lower bound on the derivative gives the same lower bound on the slope
between the endpoints. Apply the scalar mean value theorem to each quadratic form. -/
theorem schur_increment_lower_bound {F : ℝ → Two} {a b m : ℝ} (hab : a < b)
    (hc : ContinuousOn F (Icc a b)) (ha : (F a).IsHermitian) (hb : (F b).IsHermitian)
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ F t)
    (hl : ∀ t ∈ Ioo a b, m • (1 : Two) ≤ deriv F t) :
    (m * (b-a)) • (1 : Two) ≤ F b - F a := by
  apply Matrix.le_iff.mpr
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    ((hb.sub ha).sub (isHermitian_one.smul (IsSelfAdjoint.all _))) fun x ↦ ?_
  let q := fun A : Two ↦ x ⬝ᵥ A *ᵥ x
  have hq : Continuous q := by
    dsimp [q, dotProduct, mulVec]
    fun_prop
  have dq (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun s ↦ q (F s)) (q (deriv F t)) t := by
    dsimp [q, dotProduct, mulVec]
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.const_mul
    apply HasDerivAt.fun_sum
    intro j _
    exact ((hasDerivAt_pi.mp (hasDerivAt_pi.mp (hd t ht).hasDerivAt i) j)).mul_const (x j)
  obtain ⟨t, ht, hs⟩ := exists_hasDerivAt_eq_slope (fun s ↦ q (F s)) (fun s ↦ q (deriv F s))
    hab (hq.comp_continuousOn hc) dq
  have h := (Matrix.le_iff.mp (hl t ht)).dotProduct_mulVec_nonneg x
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_nonneg] at h ⊢
  change m * (x ⬝ᵥ x) ≤ q (deriv F t) at h
  rw [hs] at h
  have h' := (le_div_iff₀ (sub_pos.mpr hab)).mp h
  calc
    m * (b-a) * (x ⬝ᵥ x) = m * (x ⬝ᵥ x) * (b-a) := by ring
    _ ≤ q (F b) - q (F a) := h'

end Papers.arxiv_2612_50207.SphericalDesign
