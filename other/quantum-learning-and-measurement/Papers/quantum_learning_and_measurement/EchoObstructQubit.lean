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

public import Papers.quantum_learning_and_measurement.UnitaryChannel

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Qubit rotations, the commutator and its two observables

The phase oracle is diagonal with entries exp(it) and exp(-it).  The Choi
index convention is output first.  All matrix norms here are operator norms.
-/

noncomputable section
namespace Phase.UnitaryMemory
open Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

/-- Abbreviation for `choiOp B`. -/
abbrev echoChoi (B : Mat (Fin 2)) := choiOp B

/-- `echoPauliZ` is given by `!![1, 0; 0, -1]`. -/
def echoPauliZ : Mat (Fin 2) := !![1, 0; 0, -1]

/-- `echoZ` is given by `!![↑(Real.cos t) + ↑(Real.sin t) * Complex.I, 0; 0, ↑(Real.cos t) -
↑(Real.sin t) * Complex.I]`. -/
def echoZ (t : ℝ) : Mat (Fin 2) :=
  !![↑(Real.cos t) + ↑(Real.sin t) * Complex.I, 0;
    0, ↑(Real.cos t) - ↑(Real.sin t) * Complex.I]

/-- `echoX` is given by `!![↑(Real.cos u), ↑(Real.sin u) * Complex.I; ↑(Real.sin u) * Complex.I,
↑(Real.cos u)]`. -/
def echoX (u : ℝ) : Mat (Fin 2) :=
  !![↑(Real.cos u), ↑(Real.sin u) * Complex.I;
    ↑(Real.sin u) * Complex.I, ↑(Real.cos u)]

/-- `echoY` is given by `!![↑(Real.cos u), ↑(Real.sin u); -↑(Real.sin u), ↑(Real.cos u)]`. -/
def echoY (u : ℝ) : Mat (Fin 2) :=
  !![↑(Real.cos u), ↑(Real.sin u); -↑(Real.sin u), ↑(Real.cos u)]

/-- `echoComm` is given by `echoX u * echoY u * echoX (-u) * echoY (-u)`. -/
def echoComm (u : ℝ) : Mat (Fin 2) :=
  echoX u * echoY u * echoX (-u) * echoY (-u)

/-- `echoPlus` is given by `Matrix.of fun _ _ => 1 / 2`. -/
def echoPlus : Mat (Fin 2) := Matrix.of fun _ _ => 1 / 2

/-- `echoPlusOut` is given by `B * echoPlus * Bᴴ`. -/
def echoPlusOut (B : Mat (Fin 2)) := B * echoPlus * Bᴴ

/-- `echoStateObs` is given by `2 * echoPlusOut B 0 1`. -/
def echoStateObs (B : Mat (Fin 2)) : ℂ := 2 * echoPlusOut B 0 1

/-- `echoChannelObs` is given by `echoChoi B (0,0) (1,1)`. -/
def echoChannelObs (B : Mat (Fin 2)) : ℂ := echoChoi B (0,0) (1,1)

theorem echoPauliZ_unitary : echoPauliZᴴ * echoPauliZ = 1 := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [echoPauliZ, Matrix.mul_apply, Fin.sum_univ_two]

theorem echoZ_zero : echoZ 0 = 1 := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [echoZ]

theorem echoZ_pow (t : ℝ) (m : ℕ) : echoZ t ^ m = echoZ ((m : ℝ) * t) := by
  induction m with
  | zero => simp [echoZ_zero]
  | succ m ih =>
    rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul]
    ext i j : 1
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [echoZ, Matrix.mul_apply, Fin.sum_univ_two, Real.sin_add, Real.cos_add] <;> ring

theorem echoZ_unitary (t : ℝ) : (echoZ t)ᴴ * echoZ t = 1 := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [-Complex.ofReal_sin, -Complex.ofReal_cos, echoZ, Matrix.mul_apply, Fin.sum_univ_two] <;>
    nlinarith [Real.cos_sq_add_sin_sq t]

theorem echoZ_ball (t : ℝ) : ‖echoZ t - 1‖ ≤ |t| := by
  have hdiag : echoZ t = Matrix.diagonal (fun i => echoZ t i i) := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [-Complex.ofReal_sin, -Complex.ofReal_cos, echoZ]
  rw [hdiag, ← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal,
    pi_norm_le_iff_of_nonneg (abs_nonneg _)]
  intro i
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [Complex.sq_norm, Complex.normSq_apply, sq_abs]
  fin_cases i <;> simp [-Complex.ofReal_sin, -Complex.ofReal_cos, echoZ] <;>
    nlinarith [Real.cos_sq_add_sin_sq t, Real.one_sub_sq_div_two_le_cos (x := t)]

theorem echoX_unitary (t : ℝ) : (echoX t)ᴴ * echoX t = 1 := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [-Complex.ofReal_sin, -Complex.ofReal_cos, echoX, Matrix.mul_apply, Fin.sum_univ_two] <;>
    nlinarith [Real.cos_sq_add_sin_sq t]

theorem echoY_unitary (t : ℝ) : (echoY t)ᴴ * echoY t = 1 := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [-Complex.ofReal_sin, -Complex.ofReal_cos, echoY, Matrix.mul_apply, Fin.sum_univ_two] <;>
    nlinarith [Real.cos_sq_add_sin_sq t]

private lemma unitary_product {A B : Mat (Fin 2)} (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1) :
    (A * B)ᴴ * (A * B) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, ha, Matrix.one_mul, hb]

theorem echoComm_unitary (u : ℝ) : (echoComm u)ᴴ * echoComm u = 1 :=
  unitary_product (unitary_product (unitary_product (echoX_unitary u)
    (echoY_unitary u)) (echoX_unitary (-u))) (echoY_unitary (-u))

theorem echoPlusOut_psd (B : Mat (Fin 2)) : (echoPlusOut B).PosSemidef := by
  have hp : echoPlus.PosSemidef := by
    have he : echoPlus = echoPlusᴴ * echoPlus := by
      ext i j : 1
      norm_num [echoPlus, Matrix.mul_apply, Fin.sum_univ_two]
    rw [he]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  exact hp.mul_mul_conjTranspose_same B

theorem echoPlusOut_trace {B : Mat (Fin 2)} (h : Bᴴ * B = 1) :
    (echoPlusOut B).trace = 1 := by
  rw [echoPlusOut, Matrix.trace_mul_cycle, h, Matrix.one_mul]
  norm_num [echoPlus, Matrix.trace, Fin.sum_univ_two]


end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
