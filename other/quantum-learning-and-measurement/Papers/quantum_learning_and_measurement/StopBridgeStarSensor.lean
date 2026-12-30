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

public import Papers.quantum_learning_and_measurement.StopBridgeStarMaximum
public import Papers.quantum_learning_and_measurement.StopBridgeEmulation
public import Papers.quantum_learning_and_measurement.StopBridgeQuadratures

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}
open Phase.UnitaryMemory

open QuantumLearning.CombFactor
namespace Star
variable {m : ℕ}

/-- `mode` is given by `Matrix.single (some i) none 1 - Matrix.single none (some i) 1`. -/
def mode (i : Fin p) : Mat (Direction p) :=
  Matrix.single (some i) none 1 - Matrix.single none (some i) 1

/-- `A` is given by `Option.elim i 1 mode`. -/
def A (p : ℕ) (i : Direction p) : Mat (Direction p) := Option.elim i 1 mode

/-- `U` is given by `exponential mode`. -/
def U (p : ℕ) : MatrixPath p p := exponential mode

theorem sensor (p : ℕ) : Sensor (U p) (A p) := by
  apply exponential_sensor
  intro i
  simp [mode]

theorem mode_action (i : Fin p) : (Matrix.toEuclideanCLM (𝕜:=ℂ) (n:=Direction p)) (mode i) =
    starGenerator ℂ i := by
  ext x a
  change (Matrix.toEuclideanCLM (𝕜:=ℂ) (n:=Direction p)) (mode i) (WithLp.toLp 2 x.ofLp) a =
      kick i x a
  rw [Matrix.toEuclideanCLM_toLp,mode,Matrix.sub_mulVec,Matrix.single_mulVec,
    Matrix.single_mulVec]
  cases a <;> simp [kick,Function.update_apply]

theorem pulse_matrix (θ : Params p) : (Matrix.toEuclideanCLM (𝕜:=ℂ) (n:=Direction p)) (U p θ) =
    pulse ℂ θ := by
  let +nondep : NormedAlgebra ℚ (Mat (Direction p)) :=
    .restrictScalars ℚ ℂ (Mat (Direction p))
  have hc : Continuous (Matrix.toEuclideanCLM (𝕜:=ℂ) (n:=Direction p)) :=
    (Matrix.toEuclideanCLM (𝕜:=ℂ) (n:=Direction
        p)).toAlgEquiv.toLinearEquiv.toContinuousLinearEquiv.continuous
  rw [U,exponential,NormedSpace.map_exp _ hc,map_sum,pulse,operatorExp]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← IsScalarTower.algebraMap_smul ℂ,map_smul,mode_action,IsScalarTower.algebraMap_smul]

/-- `trivialWorkspace` is given by `Matrix.of fun w i => if w.1 = i then 1 else 0`. -/
def trivialWorkspace (p : ℕ) : Matrix (Direction p × Unit) (Direction p) ℂ :=
  Matrix.of fun w i => if w.1 = i then 1 else 0

theorem workspace_iso (p : ℕ) : (trivialWorkspace p)ᴴ * trivialWorkspace p = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.mul_apply,trivialWorkspace,Fintype.sum_prod_type,
    Matrix.one_apply,h,eq_comm]

theorem trivial_gate (X : Mat (Direction p)) : gate (trivialWorkspace p) (U p 0) X = X := by
  ext i j
  rw [gate,(sensor p).nominal,show A p none = 1 from rfl,conjTranspose_one,Matrix.mul_one]
  simp [Matrix.mul_apply,trivialWorkspace,Fintype.sum_prod_type,Matrix.kroneckerMap_apply]

theorem adapted (p : ℕ) : Adapted (controlledGate (trivialWorkspace p) (U p)) 1 := by
  refine ⟨gate_unit (workspace_iso _) ((sensor _).unitary _),fun θ =>
    gate_short (workspace_iso _) ((sensor _).unitary _) ((sensor _).unitary _),?_⟩
  intro i
  refine ⟨_,fun a b => gate_diff (sensor _) _ a b i,?_,?_⟩
  · simp [trivial_gate,A,mode]
  intro a
  by_cases h : i = a <;> simp [trivial_gate,A,mode,Matrix.one_apply,h,eq_comm]

end Star
end Phase.MemorySchedule
end

end Papers.quantum_learning_and_measurement
