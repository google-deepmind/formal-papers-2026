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

public import Papers.quantum_learning_and_measurement.OrderPOVM

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Separate the final input bit and the two inputs queried first
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls


/-- Abbreviation for `Fin 4`. -/
abbrev PairIx := Fin 4
/-- Abbreviation for `Fin 2`. -/
abbrev Bit := Fin 2
/-- Abbreviation for `Bit × PairIx`. -/
abbrev Lab := Bit × PairIx

/-- `pairBits` is given by `![0,0,1,1,2,2,3,3]`. -/
def pairBits : Ix → PairIx := ![0,0,1,1,2,2,3,3]
/-- `place` is given by `![![0,2,4,6], ![1,3,5,7]] z`. -/
def place (z : Bit) : PairIx → Ix := ![![0,2,4,6], ![1,3,5,7]] z

theorem pack (i : Ix) : place (low i) (pairBits i) = i := by
  fin_cases i <;> rfl

theorem unpack (z : Bit) (i : PairIx) : low (place z i) = z ∧ pairBits (place z i) = i := by
  fin_cases z <;> fin_cases i <;> decide +kernel

/-- `halves` in separate the final input bit and the two inputs queried first. -/
def halves : Lab ≃ Ix where
  toFun i := place i.1 i.2
  invFun j := (low j,pairBits j)
  left_inv := fun i => Prod.ext (unpack i.1 i.2).1 (unpack i.1 i.2).2
  right_inv := pack

/-- `layer` is given by `F.submatrix (place z) (place z)`. -/
def layer (F : CM) (z : Bit) : Mat PairIx := F.submatrix (place z) (place z)
/-- `layers` is given by `∑ z, layer F z`. -/
def layers (F : CM) := ∑ z, layer F z

theorem trace_layers (F : CM) : (layers F).trace = F.trace := by
  rw [layers,Matrix.trace_sum]
  have h := halves.sum_comp fun i => F i i
  rw [Fintype.sum_prod_type] at h
  exact h

theorem last_form (a b c : ℝ) (t : ℂ) : Last (shape false a b c t) := by
  rw [← plate_last]
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [plate,low] at *

theorem layer_form (a b c : ℝ) (t : ℂ) :
    layers (shape false a b c t) =
      diagonal ![(a:ℂ)+b,(c:ℂ)+c,(c:ℂ)+c,(a:ℂ)+b] := by
  rw [← plate_last, layers, Fin.sum_univ_two]
  ext i j
  simp only [Matrix.add_apply,layer,Matrix.submatrix_apply]
  fin_cases i <;> fin_cases j <;> simp [place,plate,add_comm]

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
