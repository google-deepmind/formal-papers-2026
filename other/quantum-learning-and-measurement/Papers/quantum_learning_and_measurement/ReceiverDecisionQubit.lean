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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionInstrument

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A two-level receiver and the complete instrument for each decision
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real


/-- Abbreviation for `EuclideanSpace ℂ (Fin 2)`. -/
abbrev Qubit := EuclideanSpace ℂ (Fin 2)
/-- `ket` is given by `WithLp.toLp 2 ![a,b]`. -/
def ket (a b : ℂ) : Qubit := WithLp.toLp 2 ![a,b]

theorem ket_zero (a b : ℂ) : ket a b 0 = a := rfl
theorem ket_one (a b : ℂ) : ket a b 1 = b := rfl

theorem qubit_ext {v w : Qubit} (h : v 0 = w 0) (k : v 1 = w 1) : v = w := by
  ext i
  fin_cases i
  · exact h
  · exact k

theorem qubit_norm (v : Qubit) : ‖v‖^2 = ‖v 0‖^2 + ‖v 1‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]

/-- `two` in A two-level receiver and the complete instrument for each decision. -/
def two (a b c d : ℂ) : Qubit →ₗ[ℂ] Qubit where
  toFun v := ket (a*v 0+b*v 1) (c*v 0+d*v 1)
  map_add' x y := by
    apply qubit_ext <;> simp only [ket_zero,ket_one,PiLp.add_apply] <;> ring
  map_smul' r x := by
    apply qubit_ext <;> simp only [ket_zero,ket_one,PiLp.smul_apply,RingHom.id_apply,smul_eq_mul]
      <;> ring

theorem two_apply (a b c d : ℂ) (v : Qubit) :
    two a b c d v = ket (a*v 0+b*v 1) (c*v 0+d*v 1) := rfl

/-- `rotated` is given by `ket (Real.cos r) (Real.sin r)`. -/
def rotated (r : ℝ) := ket (Real.cos r) (Real.sin r)

variable {A : Type*} [Fintype A]

/-- `implement` in A two-level receiver and the complete instrument for each decision. -/
def implement (M : Readout A) : Instrument Qubit Qubit A where
  op i := two (M.a i) (M.b i) (M.c i) (M.d i)
  total v := by
    simp only [qubit_norm,two_apply,ket_zero,ket_one]
    exact complex_complete M (v 0) (v 1)

theorem implemented (M : Readout A) (r : ℝ) :
    outcome (implement M) (rotated r) = prob M r := by
  ext i
  change ‖two (M.a i) (M.b i) (M.c i) (M.d i) (rotated r)‖^2 = _
  rw [qubit_norm,two_apply,ket_zero,ket_one]
  simp only [rotated,ket_zero,ket_one,← Complex.ofReal_mul,← Complex.ofReal_add,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,prob,intensity]

end QuantumLearning.Receiver.Decision



end

end Papers.quantum_learning_and_measurement
