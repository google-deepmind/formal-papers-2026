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

public import Papers.quantum_learning_and_measurement.StopBridgeSlotExperiment
public import Papers.quantum_learning_and_measurement.FisherLaw

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Radius.Slot
open Phase.UnitaryMemory Phase.Operations

variable {D A B R κ η ω ι : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ι] [DecidableEq ι]
  {m n j : ℕ}

open Phase.Metrology
variable {U Z : Mat D} {F : Operation (Slots m D) B} {f : ℝ → Mat D} {t : ℝ}

/-- `original` is given by `F (copies m (choiOp V))`. -/
def original (F : Operation (Slots m D) B) (V : Mat D) := F (copies m (choiOp V))

/-- `effective` is given by `average U F (choiOp (pureGate m U V))`. -/
def effective (U : Mat D) (F : Operation (Slots m D) B) (V : Mat D) :=
  average U F (choiOp (pureGate m U V))

omit [Fintype B] [DecidableEq B] in
theorem average_nominal (hm : 0 < m) (U : Mat D) (F : Operation (Slots m D) B) :
    average U F (choiOp U) = original F U := by
  have he (i : Fin m) :
      Function.update (fun _ => choiOp U) i (choiOp U) = (fun _ => choiOp U) :=
    Function.update_eq_self i (fun _ => choiOp U)
  rw [average_apply]
  simp only [he]
  exact matrixMean_const hm (original F U)

omit [Fintype B] [DecidableEq B] in
theorem nominal (hm : 0 < m) (hu : Uᴴ * U = 1) (F : Operation (Slots m D) B) :
    effective U F U = original F U := by
  rw [effective,pureGate_nominal hu,average_nominal hm]

omit [Fintype B] [DecidableEq B] in
theorem cancellation (hm : 0 < m) (U : Mat D) (F : Operation (Slots m D) B)
    (X : Mat (D × D)) :
    average U F (m • X) = F (tangent m (choiOp U) X) := by
  rw [← Nat.cast_smul_eq_nsmul ℂ,map_smul,average_apply,smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'),one_smul,tangent,map_sum]

theorem along (hm : 0 < m) (hu : Uᴴ * U = 1) (he : f t = U)
    (hf : HasDerivAt f Z t) :
    HasDerivAt (fun x => pureGate m U (f x)) (m • Z) t := by
  have hh := ((hf.mul_const Uᴴ).fun_pow' (m-1)).fun_mul hf
  simp only [he,mul_eq_one_comm.mp hu,one_pow,Matrix.one_mul,Matrix.mul_one,
    Matrix.smul_mul,Matrix.mul_assoc,hu,Finset.sum_const,Finset.card_range,
    ← succ_nsmul,Nat.sub_add_cancel hm] at hh
  exact hh

end Phase.Radius.Slot
end

end Papers.quantum_learning_and_measurement
