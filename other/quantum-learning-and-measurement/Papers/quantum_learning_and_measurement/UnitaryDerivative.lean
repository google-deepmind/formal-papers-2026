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

public import Papers.quantum_learning_and_measurement.UnitaryInsertion
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Star

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Derivatives of the actual joint tester probabilities

The product rule gives a sum of insertion columns. Hermiticity turns
the derivative of an outcome probability into twice the real part of
the corresponding amplitude overlap.
-/

noncomputable section
namespace Phase.UnitaryMemory
open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator

variable {m p : ℕ} {n Ω : Type} [Fintype n] [DecidableEq n] [Fintype Ω]
    {H : Ω → Mat (Slots m n)} {f : (Fin p → ℝ) → Mat n}
    {A : Option (Fin p) → Mat n}

theorem product_derivative (hm : 0 < m) (hf : Sensor f A) (i : Fin p) (s : Slots m n) :
    HasDerivAt (fun t : ℝ => productKet m (f (Pi.single i t)) s)
      ((m : ℂ) * meanColumns m A s (some i)) 0 := by
  have hd (b : Fin m) : HasDerivAt
      (fun t : ℝ => choiKet (f (Pi.single i t)) (s b)) (choiKet (A (some i)) (s b)) 0 :=
    (LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℂ (s b).1 (s
        b).2)).hasFDerivAt.comp_hasDerivAt
      0 (hf.diff i)
  have he : (m : ℂ) * meanColumns m A s (some i) = ∑ b : Fin m, insertColumns A b s (some i) := by
    rw [← Matrix.sum_apply, sum_matrixMean hm, Matrix.smul_apply]
    rfl
  rw [he]
  have hh := HasDerivAt.fun_finsetProd (u := Finset.univ) (fun b _ => hd b)
  simp only [Pi.single_zero, hf.nominal, smul_eq_mul] at hh
  simp only [productKet, insert_entry]
  exact hh

section
variable {α : Type} [Fintype α] {D : Mat α}

lemma hermitian_pair (h : D.IsHermitian) (x y : α → ℂ) :
    star (star x ⬝ᵥ (D *ᵥ y)) = star y ⬝ᵥ (D *ᵥ x) := by
  rw [← trace_outer, ← trace_outer, ← trace_conjTranspose, conjTranspose_mul,
    h.eq, trace_mul_comm]
  have he : (vecMulVec y (star x))ᴴ = vecMulVec x (star y) := by
    ext i j
    simp [vecMulVec, mul_comm]
  rw [he]

lemma effect_derivative (hD : D.IsHermitian) (X : ℝ → α → ℂ) (v : α → ℂ)
    (h : ∀ a, HasDerivAt (fun t => X t a) (v a) 0) :
    HasDerivAt (fun t => (star (X t) ⬝ᵥ (D *ᵥ X t)).re)
      (2 * (star (X 0) ⬝ᵥ (D *ᵥ v)).re) 0 := by
  have hm (a : α) : HasDerivAt (fun t => (D *ᵥ X t) a) ((D *ᵥ v) a) 0 :=
    HasDerivAt.fun_sum (u := Finset.univ) fun b _ => (h b).const_mul (D a b)
  have hh := HasDerivAt.fun_sum (u := Finset.univ) fun a _ => (h a).star.mul (hm a)
  rw [Finset.sum_add_distrib] at hh
  change HasDerivAt (fun t => star (X t) ⬝ᵥ (D *ᵥ X t))
      (star v ⬝ᵥ (D *ᵥ X 0) + star (X 0) ⬝ᵥ (D *ᵥ v)) 0 at hh
  rw [← hermitian_pair hD (X 0) v] at hh
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hh
  simpa only [Function.comp_def, Complex.reCLM_apply, Complex.add_re, Complex.star_def,
    Complex.conj_re, two_mul] using hr

end

/-- Nominal overlap with one averaged insertion in an outcome effect. -/
def overlap (D : Mat (Slots m n)) (A : Option (Fin p) → Mat n) (i : Option (Fin p)) : ℂ :=
  star (productKet m (A none)) ⬝ᵥ (D *ᵥ fun s => meanColumns m A s i)

theorem nominal_overlap (hm : 0 < m) (ht : JointTester H) (hf : Sensor f A) (ω : Ω) :
    overlap (H ω) A none = (outputLaw H f 0 ω : ℂ) := by
  rw [overlap, mean_nominal hm, ← hf.nominal]
  exact output_complex ht 0 ω

theorem output_derivative (hm : 0 < m) (ht : JointTester H) (hf : Sensor f A)
    (ω : Ω) (i : Fin p) :
    HasDerivAt (fun t : ℝ => outputLaw H f (Pi.single i t) ω)
      (2 * (m : ℝ) * (overlap (H ω) A (some i)).re) 0 := by
  let X := fun t : ℝ => productKet m (f (Pi.single i t))
  let v := fun s => meanColumns m A s (some i)
  have hd := effect_derivative (ht.positive ω).isHermitian X ((m : ℂ) • v)
    (product_derivative hm hf i)
  have hx : X 0 = productKet m (A none) := by simp [X, hf.nominal]
  rw [hx, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, Complex.mul_re,
    Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, ← mul_assoc] at hd
  simp only [outputLaw, rp, product_outer, trace_outer]
  exact hd

end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
