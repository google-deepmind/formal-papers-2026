/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.UnitaryPureSpace
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Measurement moments and derivatives

The readout weights multiply the nominal amplitude coordinate by
coordinate. Their second moments and linear responses can therefore be
evaluated before any isometric change of output coordinates.
-/

open Matrix QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.UnitaryMemory

variable {Ω h : Type} [Fintype Ω] [Fintype h]

lemma pure_weighted_product {x y ψ : Ket Ω} {u v : Ω → ℝ}
    (hx : ∀ i, x i = (u i : ℂ) * ψ i) (hy : ∀ i, y i = (v i : ℂ) * ψ i) :
    ∑ i, ‖ψ i‖ ^ 2 * u i * v i = (⟪x,y⟫_ℂ).re := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.star_apply, hx, hy, Complex.star_def, Complex.sq_norm, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma pure_weighted_mean {x ψ : Ket Ω} {u : Ω → ℝ}
    (hx : ∀ i, x i = (u i : ℂ) * ψ i) :
    ∑ i, ‖ψ i‖ ^ 2 * u i = (⟪x,ψ⟫_ℂ).re := by
  simpa using pure_weighted_product (v := fun _ => 1) (y := ψ) hx (fun i => by simp)

lemma pure_weighted_diff {ψ : ℝ → Ket Ω} {η z : Ket Ω} {u : Ω → ℝ}
    (hd : HasDerivAt ψ η 0) (hz : ∀ i, z i = (u i : ℂ) * ψ 0 i) :
    HasDerivAt (fun t : ℝ => ∑ i, ‖ψ t i‖ ^ 2 * u i) (2 * (⟪z,η⟫_ℂ).re) 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Complex.re_sum, Finset.mul_sum]
  refine HasDerivAt.fun_sum (A := fun i t => ‖ψ t i‖ ^ 2 * u i) (fun i _ => ?_)
  have h : HasDerivAt (fun t => ψ t i) (η i) 0 :=
    ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  convert h.norm_sq.mul_const (u i) using 1
  rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply, RCLike.re_to_complex]
  simp only [Pi.star_apply, hz, Complex.star_def, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

omit [Fintype Ω] in
lemma pure_act_diff [Finite Ω] {ψ : ℝ → Ket h} {η : Ket h}
    (R : Matrix Ω h ℂ) (hd : HasDerivAt ψ η 0) :
    let _ := Fintype.ofFinite Ω
    HasDerivAt (fun t => act R (ψ t)) (act R η) 0 := by
  classical
  let _ := Fintype.ofFinite Ω
  exact (R.toEuclideanLin.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd


end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
