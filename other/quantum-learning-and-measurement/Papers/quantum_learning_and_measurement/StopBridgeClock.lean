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

public import Papers.quantum_learning_and_measurement.StopBridgeAssemble
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.EchoMemory.Probes

variable {n a b ι κ η ω ρ : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
  [Fintype b] [DecidableEq b] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ρ] [DecidableEq ρ]
  {s p t u v m : ℕ}
namespace Weyl
variable [NeZero s]
local notation "χ" => ZMod.stdAddChar

theorem clock_neg (x : ZMod s) : star (χ x) = χ (-x) := by
  have hp : 0 < ringChar (ZMod s) := by rw [ZMod.ringChar_zmod_n]; exact NeZero.pos _
  exact (AddChar.starComp_apply hp (φ:=χ) x).trans (AddChar.inv_apply _ _)

theorem clock_square (x : ZMod s) : star (χ x) * χ x = 1 := by
  rw [clock_neg,← AddChar.map_add_eq_mul,neg_add_cancel,AddChar.map_zero_eq_one]

theorem orthogonal (x y : ZMod s) :
    ∑ j, star (χ (j*x)) * χ (j*y) = if x = y then (s : ℂ) else 0 := by
  simp_rw [clock_neg,← AddChar.map_add_eq_mul,neg_add_eq_sub,← mul_sub]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar s),ZMod.card]
  by_cases h : x=y <;> simp [h,sub_eq_zero,eq_comm]

/-- `pulse` is given by `Matrix.of fun x y => if x = y + k then χ (y*l) else 0`. -/
def pulse (k l : ZMod s) : Mat (ZMod s) :=
  Matrix.of fun x y => if x = y + k then χ (y*l) else 0

theorem pulse_isometry (k l : ZMod s) : (pulse k l)ᴴ * pulse k l = 1 := by
  ext x y
  simp [Matrix.mul_apply,pulse,Matrix.one_apply,apply_ite star,ite_mul]
  by_cases h : x = y
  · simpa [h] using clock_square (y*l)
  simp [h,Ne.symm h]

theorem pulse_hs (k l u v : ZMod s) :
    hs (pulse k l) (pulse u v) = if k = u ∧ l = v then (s : ℂ) else 0 := by
  simp only [hs,Matrix.trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,pulse,of_apply,
    apply_ite star,star_zero,ite_mul,zero_mul,Finset.sum_ite_eq',mem_univ,ite_true]
  by_cases h : k = u
  · simpa [h] using orthogonal l v
  simp [h]

theorem pulse_adjoint (k l : ZMod s) : (pulse k l)ᴴ = χ (k*l) • pulse (-k) (-l) := by
  ext x y
  simp only [conjTranspose_apply,pulse,of_apply,Matrix.smul_apply,smul_eq_mul,apply_ite star,
    star_zero,clock_neg]
  by_cases h : y = x + k
  · subst y
    simp only [ite_true,add_neg_cancel_right,← AddChar.map_add_eq_mul]
    congr 1
    ring
  have h' : x ≠ y + -k := by intro he; exact h (by rw [he]; abel)
  simp [h,h']

end Weyl
end Phase.EchoMemory.Probes
end

end Papers.quantum_learning_and_measurement
