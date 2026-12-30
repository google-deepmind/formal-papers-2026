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

public import Papers.quantum_learning_and_measurement.EchoObstructQubit
public import Papers.quantum_learning_and_measurement.UnitaryPureGate

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Fixed changes of basis for the four groups of calls

The basis for axis a has columns (1,a) and (1,-a), each divided by √2.
Taking a = 1, i, -1, -i realizes X, Y, -X and -Y respectively.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace Phase.UnitaryMemory

/-- `echoBasis` is given by `(↑(Real.sqrt (1/2)) : ℂ) • !![1,1; a,-a]`. -/
def echoBasis (a : ℂ) : Mat (Fin 2) :=
  (↑(Real.sqrt (1/2)) : ℂ) • !![1,1; a,-a]

/-- `echoGroup` is given by `echoBasis a * (V^k) * (echoBasis a)ᴴ`. -/
def echoGroup (k : ℕ) (a : ℂ) (V : Mat (Fin 2)) : Mat (Fin 2) :=
  echoBasis a * (V^k) * (echoBasis a)ᴴ

/-- `echoFour` has type `Mat (Fin 2)` in fixed changes of basis for the four groups of calls. -/
def echoFour (m : ℕ) (V : Mat (Fin 2)) : Mat (Fin 2) :=
  let k := m / 4
  echoGroup k 1 V * echoGroup k Complex.I V *
    echoGroup k (-1) V * echoGroup k (-Complex.I) V

theorem echoBasis_unitary {a : ℂ} (ha : ‖a‖ = 1) :
    (echoBasis a)ᴴ * echoBasis a = 1 := by
  have he : conj a * a = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ha]
    norm_num
  unfold echoBasis
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Complex.star_def, Complex.conj_ofReal, ← sq, ← Complex.ofReal_pow,
    Real.sq_sqrt (by norm_num)]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, he]

theorem echoGroup_unitary {a : ℂ} (ha : ‖a‖ = 1) (k : ℕ)
    {V : Mat (Fin 2)} (hv : Vᴴ * V = 1) :
    (echoGroup k a V)ᴴ * echoGroup k a V = 1 := by
  have hb := echoBasis_unitary ha
  have hs : (echoBasis a)ᴴ ∈ unitaryGroup (Fin 2) ℂ :=
    mem_unitaryGroup_iff'.mpr (by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose, mul_eq_one_comm.mp hb])
  exact mem_unitaryGroup_iff'.mp (mul_mem
    (mul_mem (mem_unitaryGroup_iff'.mpr hb) (pow_mem (mem_unitaryGroup_iff'.mpr hv) k)) hs)

theorem echoFour_unitary (m : ℕ) {V : Mat (Fin 2)} (hv : Vᴴ * V = 1) :
    (echoFour m V)ᴴ * echoFour m V = 1 := by
  apply mem_unitaryGroup_iff'.mp
  refine mul_mem (mul_mem (mul_mem ?_ ?_) ?_) ?_ <;>
    exact mem_unitaryGroup_iff'.mpr (echoGroup_unitary (by simp) _ hv)

private lemma echo_group_formula {a : ℂ} (ha : ‖a‖ = 1) (k : ℕ) (t : ℝ) :
    let c : ℂ := ↑(Real.cos ((k : ℝ)*t))
    let s : ℂ := ↑(Real.sin ((k : ℝ)*t))
    echoGroup k a (echoZ t) = !![c, s * Complex.I * conj a; s * Complex.I * a, c] := by
  have he : a * conj a = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ha]
    norm_num
  dsimp only
  rw [echoGroup, echoZ_pow, echoBasis, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Complex.star_def, Complex.conj_ofReal, ← sq, ← Complex.ofReal_pow,
    Real.sq_sqrt (by norm_num)]
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two] <;>
    simp [echoZ]
  · ring
  · ring
  · ring
  · linear_combination Complex.cos ((k : ℂ)*↑t) * he

theorem echoFour_comm (m : ℕ) (t : ℝ) :
    echoFour m (echoZ t) = echoComm (((m / 4 : ℕ) : ℝ)*t) := by
  dsimp only [echoFour, echoComm]
  rw [echo_group_formula (a := 1) (by simp), echo_group_formula (a := Complex.I) (by simp),
    echo_group_formula (a := -1) (by simp), echo_group_formula (a := -Complex.I) (by simp)]
  simp [echoX, echoY, mul_assoc]

theorem echoFour_budget (m : ℕ) : 4*(m/4) + m%4 = m := by omega

theorem echo_pureGate_id {m : ℕ} (hm : 4 ≤ m) (V : Mat (Fin 2)) :
    pureGate m 1 V = V ^ m := by
  rw [pureGate, Matrix.conjTranspose_one, Matrix.mul_one, ← pow_succ,
    Nat.sub_add_cancel (show 1 ≤ m by omega)]


end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
