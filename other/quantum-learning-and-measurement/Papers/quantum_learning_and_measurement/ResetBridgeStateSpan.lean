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

public import Papers.quantum_learning_and_measurement.ResetBridgeStateDistance

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Extension of state tests by complex linearity
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open Phase Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset.Testing

universe u v
variable {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y F G Z J S T : Mat n} {M : ℕ}
variable {Ω : Type v} [Fintype Ω]
namespace State
open QuantumLearning.Block.Lower


theorem span_psd (f : Mat n →ₗ[ℂ] ℂ) (h : ∀ X, proc (space n) X → f X = 0)
    (hx : X.PosSemidef) : f X = 0 := by
  by_cases ht : X.trace = 0
  · have he := trace_re_zero hx (by rw [ht,Complex.zero_re])
    rw [he,map_zero]
  have hp : 0 ≤ X.trace⁻¹ := inv_nonneg.mpr hx.trace_nonneg
  have hs := process_valid (hx.smul hp)
    (by rw [trace_smul,smul_eq_mul,inv_mul_cancel₀ ht])
  have he := h _ hs
  rw [process,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at he
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))).resolve_left (inv_ne_zero ht)

theorem span_all (f : Mat n →ₗ[ℂ] ℂ) (h : ∀ X, proc (space n) X → f X = 0)
    (X : Mat n) : f X = 0 := by
  have hs (Z : Mat n) : f Z + f Zᴴ = 0 := by
    have a := span_psd f h (posSemidef_self_mul_conjTranspose (Z+1))
    rw [conjTranspose_add,conjTranspose_one,Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,
      Matrix.mul_one,map_add,map_add,map_add,
      span_psd f h (posSemidef_self_mul_conjTranspose Z),
      span_psd f h PosSemidef.one,zero_add,add_zero] at a
    exact a
  have b := hs (Complex.I • X)
  rw [conjTranspose_smul,Complex.star_def,Complex.conj_I,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,neg_mul,← sub_eq_add_neg,← mul_sub] at b
  have he := sub_eq_zero.mp ((mul_eq_zero.mp b).resolve_left Complex.I_ne_zero)
  have c := hs X
  rw [← he,← two_mul] at c
  exact (mul_eq_zero.mp c).resolve_left (by norm_num)

omit [DecidableEq n] [Nonempty n] in
/-- `insert` in extension of state tests by complex linearity. -/
def insert (T : Mat (Fin M → n)) (Y : Fin M → Mat n) (t : Fin M) :
    Mat n →ₗ[ℂ] ℂ where
  toFun Z := (T * tensor (Function.update Y t Z)).trace
  map_add' X Y' := by
    have h := tensor_split (Function.update Y t (X+Y')) t
      (a:=1) (b:=1) (X₀:=X) (X₁:=Y') (by simp)
    simp only [Function.update_idem,one_smul] at h
    simp only [h,Matrix.mul_add,trace_add]
  map_smul' c X := by
    have h := tensor_split (Function.update Y t (c • X)) t
      (a:=c) (b:=0) (X₀:=X) (X₁:=X) (by simp)
    simp only [Function.update_idem,zero_smul,add_zero] at h
    simp only [h,Matrix.mul_smul,trace_smul,RingHom.id_apply]

end State
end QuantumLearning.Reset.Testing

end

end Papers.quantum_learning_and_measurement
