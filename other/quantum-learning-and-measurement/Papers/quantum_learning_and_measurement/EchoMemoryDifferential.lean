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

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Papers.quantum_learning_and_measurement.EchoMemoryFactor
public import Mathlib.Analysis.Calculus.Deriv.Star

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# First derivatives of finite matrix amplitudes and output Choi matrices
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace Phase.EchoMemory

variable {a b d : Type} [Fintype a] [Fintype b] [Fintype d]
  {A : ℝ → Matrix b a ℂ} {P : Matrix b a ℂ} {x : ℝ}

omit [Fintype b] in
omit [Fintype a] in
lemma matrix_entry [Finite a] (h : HasDerivAt A P x) (i : b) (j : a) :
    HasDerivAt (fun t => A t i j) (P i j) x := by
  let _ := Fintype.ofFinite a
  have hA : HasDerivAt (fun t i j => A t i j) (fun i j => P i j) x := h
  exact hasDerivAt_pi.mp (hasDerivAt_pi.mp hA i) j

omit [Fintype b] in
omit [Fintype a] in
lemma matrix_from_entries [Finite a] (h : ∀ i j, HasDerivAt (fun t => A t i j) (P i j) x) :
    HasDerivAt A P x := by
  let _ := Fintype.ofFinite a
  have hA : HasDerivAt (fun t i j => A t i j) (fun i j => P i j) x :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => h i j
  exact hA

omit [Fintype a] [Fintype b] [Fintype d] in
lemma matrix_action [Finite a] [Finite b] [Finite d] {e : Type} [Finite e]
    (L : Matrix b a ℂ →ₗ[ℂ] Matrix d e ℂ)
    (h : HasDerivAt A P x) : HasDerivAt (fun t => L (A t)) (L P) x := by
  let _ := Fintype.ofFinite a
  let _ := Fintype.ofFinite b
  let _ := Fintype.ofFinite d
  let _ := Fintype.ofFinite e
  let M : (b → a → ℂ) →ₗ[ℂ] (d → e → ℂ) := (Matrix.ofLinearEquiv ℂ).symm.toLinearMap.comp
    (L.comp (Matrix.ofLinearEquiv ℂ).toLinearMap)
  let E := LinearMap.toContinuousLinearMap (M.restrictScalars ℝ)
  have hA : HasDerivAt (fun t i j => A t i j) (fun i j => P i j) x := h
  exact E.hasFDerivAt.comp_hasDerivAt x hA

omit [Fintype b] in
omit [Fintype d] in
lemma matrix_product [Finite d] {B : ℝ → Matrix a d ℂ} {Q : Matrix a d ℂ}
    (ha : HasDerivAt A P x) (hb : HasDerivAt B Q x) :
    HasDerivAt (fun t => A t * B t) (P * B x + A x * Q) x := by
  let _ := Fintype.ofFinite d
  apply matrix_from_entries
  intro i j
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (fun k _ => (matrix_entry ha i k).fun_mul (matrix_entry hb k j))
  simpa only [Matrix.mul_apply,Matrix.add_apply,Finset.sum_add_distrib] using h

omit [Fintype a] [Fintype b] in
lemma outer_derivative [Finite a] [Finite b] (h : HasDerivAt A P x) :
    HasDerivAt (fun t => outer (A t) (A t)) (response (A x) P) x := by
  let _ := Fintype.ofFinite a
  let _ := Fintype.ofFinite b
  apply matrix_from_entries
  intro i j
  simp only [response,Matrix.add_apply,outer_apply,← Complex.star_def]
  exact (matrix_entry h i.1 i.2).fun_mul (matrix_entry h j.1 j.2).star

omit [Fintype a] [Fintype b] in
lemma response_smul_nat (P Q : Matrix b a ℂ) (m : ℕ) :
    response P ((m:ℂ) • Q) = (m:ℂ) • response P Q := by
  ext i j
  simp only [response,outer_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,map_mul,
    map_natCast]
  ring

variable {ω : Type} [Fintype ω]

omit [Fintype a] [Fintype b] in
lemma output_derivative [Finite a] [Finite b] {B : ℝ → ω → Matrix b a ℂ} {Y : ω → Matrix b a ℂ}
    (h : ∀ p, HasDerivAt (fun t => B t p) (Y p) x) :
    HasDerivAt (fun t => output (B t)) (outputD (B x) Y) x := by
  let _ := Fintype.ofFinite a
  let _ := Fintype.ofFinite b
  apply matrix_from_entries
  intro i j
  simp only [output,outputD,Matrix.sum_apply]
  exact HasDerivAt.fun_sum fun p _ => matrix_entry (outer_derivative (h p)) i j

omit [Fintype a] [Fintype b] in
lemma outputD_sum {m : ℕ} (B : ω → Matrix b a ℂ) (Y : Fin m → ω → Matrix b a ℂ) :
    outputD B (fun h => ∑ j, Y j h) = ∑ j, outputD B (Y j) := by
  unfold outputD
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  ext i k
  simp only [response,Matrix.add_apply,outer_apply,Matrix.sum_apply,map_sum,Finset.sum_mul,
    Finset.mul_sum,Finset.sum_add_distrib]


end Phase.EchoMemory
end

end Papers.quantum_learning_and_measurement
