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

public import Papers.fourier_ten_percent.FourierFreeModel
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Realization of a finite marginal law on fixed coordinates. Reflect the
distinguished basis vector into the vector of square roots of the masses.
The sign of the reflection ensures a nonzero denominator on the entire
closed simplex. Conjugating diagonal color observables by this reflection
gives a continuous family of matrices with the prescribed vacuum moments. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierFreeModel
open Matrix Finset
open scoped ComplexConjugate

variable {I : Type*} [Fintype I] [DecidableEq I] [One I]

/-- Probability weights on a finite set, with nonnegative entries and total mass one. -/
abbrev Mass (I : Type*) [Fintype I] := {p : I → ℝ // (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}


/-- The nonnegative square root of a color weight, embedded into the complex numbers. -/
@[expose] def amplitude (p : Mass I) (i : I) : ℂ := Real.sqrt (p.val i)

omit [DecidableEq I] [One I] in
@[simp] theorem amplitude_sq (p : Mass I) (i : I) : amplitude p i ^ 2 = (p.val i : ℂ) := by
  unfold amplitude
  exact_mod_cast Real.sq_sqrt (p.property.1 i)

omit [DecidableEq I] in
private theorem denominator_ne (p : Mass I) : 1 + amplitude p 1 ≠ 0 := by
  have h : 0 < 1 + Real.sqrt (p.val 1) := by positivity
  unfold amplitude
  exact_mod_cast h.ne'

private def augmented (p : Mass I) (i : I) : ℂ :=
  (if i = 1 then 1 else 0) + amplitude p i

private theorem augmented_sq (p : Mass I) :
    ∑ i, augmented p i ^ 2 = 2 * (1 + amplitude p 1) := by
  have scalar (i : I) : augmented p i ^ 2 = (if i = 1 then 1 + 2 * amplitude p i else 0) +
      (p.val i : ℂ) := by
    rw [← amplitude_sq p i]
    unfold augmented
    split_ifs <;> ring
  simp_rw [scalar]
  rw [Finset.sum_add_distrib, ← Complex.ofReal_sum, p.property.2]
  simp
  ring

/-- The real symmetric Householder reflection, in complex coordinates. -/
def colorRotation (p : Mass I) : Matrix I I ℂ :=
  1 - (1 + amplitude p 1)⁻¹ • vecMulVec (augmented p) (augmented p)

private theorem rankOne_sq (p : Mass I) :
    let B := vecMulVec (augmented p) (augmented p)
    B * B = (2 * (1 + amplitude p 1)) • B := by
  ext i j
  change ∑ k, (augmented p i * augmented p k) * (augmented p k * augmented p j) = _
  calc
    _ = ∑ k, (augmented p i * augmented p j) * augmented p k ^ 2 := by
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by rw [← Finset.mul_sum, augmented_sq]; simp [vecMulVec, mul_comm]

theorem colorRotation_sq (p : Mass I) : colorRotation p * colorRotation p = 1 := by
  let B := vecMulVec (augmented p) (augmented p)
  let c := (1 + amplitude p 1)⁻¹
  change (1 - c • B) * (1 - c • B) = 1
  rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
    show B * B = _ from rankOne_sq p, smul_smul, smul_smul]
  have hc : c * (c * (2 * (1 + amplitude p 1))) = c + c := by
    dsimp [c]
    field_simp [denominator_ne p]
    ring
  rw [mul_assoc, hc, add_smul]
  abel

theorem colorRotation_col (p : Mass I) (i : I) : colorRotation p i 1 = - amplitude p i := by
  simp only [colorRotation, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, vecMulVec_apply, augmented]
  by_cases hi : i = 1 <;> simp [hi] <;> field_simp [denominator_ne p]; ring

theorem colorRotation_symm (p : Mass I) (i j : I) : colorRotation p i j = colorRotation p j i := by
  simp [colorRotation, Matrix.one_apply, vecMulVec, eq_comm, mul_comm]

theorem colorRotation_star (p : Mass I) : (colorRotation p)ᴴ = colorRotation p := by
  ext i j
  rw [Matrix.conjTranspose_apply, colorRotation_symm p j i]
  by_cases hi : i = 1 <;> by_cases hj : j = 1 <;> by_cases hij : i = j <;>
    simp [colorRotation, Matrix.one_apply, vecMulVec, augmented, amplitude, hi, hj, hij]

/-- Matrix representing an arbitrary scalar observable of a single color. -/
@[expose] def colorMatrix (p : Mass I) (f : I → ℂ) : Matrix I I ℂ :=
  colorRotation p * diagonal f * colorRotation p

theorem colorMatrix_one (p : Mass I) : colorMatrix p 1 = 1 := by
  change colorRotation p * diagonal (fun _ => 1) * colorRotation p = 1
  rw [Matrix.diagonal_one, mul_one, colorRotation_sq]

theorem colorMatrix_mul (p : Mass I) (f g : I → ℂ) :
    colorMatrix p (f * g) = colorMatrix p f * colorMatrix p g := by
  unfold colorMatrix
  change colorRotation p * diagonal (fun i => f i * g i) * colorRotation p = _
  rw [← diagonal_mul_diagonal f g]
  simp only [mul_assoc]
  rw [← mul_assoc (colorRotation p) (colorRotation p), colorRotation_sq, one_mul]

theorem colorMatrix_star (p : Mass I)
    (f : I → ℂ) : (colorMatrix p f)ᴴ = colorMatrix p (star f) := by
  simp [colorMatrix, conjTranspose_mul, colorRotation_star, diagonal_conjTranspose, mul_assoc]

theorem colorMatrix_mean (p : Mass I) (f : I → ℂ) :
    colorMatrix p f 1 1 = ∑ i, (p.val i : ℂ) * f i := by
  unfold colorMatrix
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_diagonal, colorRotation_symm p 1 i, colorRotation_col, ← amplitude_sq p i]
  ring

omit [DecidableEq I] [One I] in
private theorem continuous_amplitude (i : I) : Continuous fun p : Mass I => amplitude p i :=
  Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
    ((continuous_apply i).comp continuous_subtype_val))

theorem continuous_colorRotation (i j : I) :
    Continuous fun p : Mass I => colorRotation p i j := by
  change Continuous (fun p : Mass I => (1 : Matrix I I ℂ) i j -
    (1 + amplitude p 1)⁻¹ * (((if i = 1 then 1 else 0) + amplitude p i) *
    ((if j = 1 then 1 else 0) + amplitude p j)))
  exact continuous_const.sub (((continuous_const.add (continuous_amplitude 1)).inv₀
    denominator_ne).mul ((continuous_const.add (continuous_amplitude i)).mul
    (continuous_const.add (continuous_amplitude j))))

theorem continuous_colorMatrix (f : I → ℂ) (i j : I) :
    Continuous fun p : Mass I => colorMatrix p f i j := by
  unfold colorMatrix
  rw [show (fun p : Mass I => (colorRotation p * diagonal f * colorRotation p) i j) =
      (fun p : Mass I => ∑ k, colorRotation p i k * f k * colorRotation p k j) by
        funext p; rw [Matrix.mul_apply]; simp only [Matrix.mul_diagonal]]
  exact continuous_finsetSum _ fun k _ =>
    ((continuous_colorRotation i k).mul continuous_const).mul (continuous_colorRotation k j)


section Operators
open Monoid.CoprodI
variable {S : Type*} {G : S → Type*} [DecidableEq S] [∀ s, Monoid (G s)]
  [∀ s, DecidableEq (G s)] [∀ s, Fintype (G s)]

/-- A finite marginal law now acts on a common Hilbert space for every mass
parameter. Strictly positive masses will give cyclicity of the vacuum. -/
@[expose] def colorOperator (p : ∀ s, Mass (G s)) (s : S) (f : G s → ℂ) : Operator (Word G) :=
  block (splitWord s) (colorMatrix (p s) f)

theorem colorOperator_one (p : ∀ s, Mass (G s)) (s : S) : colorOperator p s 1 = 1 := by
  simp [colorOperator, colorMatrix_one]

theorem colorOperator_mul (p : ∀ s, Mass (G s)) (s : S) (f g : G s → ℂ) :
    colorOperator p s (f * g) = colorOperator p s f * colorOperator p s g := by
  simp [colorOperator, colorMatrix_mul, block_mul]

theorem continuous_colorOperator (s : S) (f : G s → ℂ) :
    Continuous fun (p : ∀ s, Mass (G s)) => colorOperator p s f :=
  continuous_block _ _ fun i j => (continuous_colorMatrix f i j).comp (continuous_apply s)

/-- A finite word in functions of colors, evaluated on the reduced-word Hilbert space. -/
@[expose] def colorWord (p : ∀ s, Mass (G s)) (w : List (Σ s, G s → ℂ)) : Operator (Word G) :=
  (w.map fun a => colorOperator p a.1 a.2).prod

theorem continuous_colorWord (w : List (Σ s, G s → ℂ)) :
    Continuous fun (p : ∀ s, Mass (G s)) => colorWord p w := by
  induction w with
  | nil => exact continuous_const
  | cons a w ih => exact (continuous_colorOperator a.1 a.2).mul ih

/-- Continuity of the norm of any fixed finite linear combination of color
words as the marginal weights vary on their product of simplices. -/
theorem continuous_colorPolynomial_norm {K : Type*} (terms : Finset K) (c : K → ℂ)
    (w : K → List (Σ s, G s → ℂ)) :
    Continuous fun (p : ∀ s, Mass (G s)) => ‖∑ k ∈ terms, c k • colorWord p (w k)‖ := by
  apply Continuous.norm
  apply continuous_finsetSum
  intro k _
  exact (continuous_colorWord (w k)).const_smul (c k)

end Operators

end FourierFreeModel

end

end Papers.fourier_ten_percent
