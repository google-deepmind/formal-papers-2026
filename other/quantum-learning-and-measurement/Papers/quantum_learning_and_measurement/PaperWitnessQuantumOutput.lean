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

public import Papers.quantum_learning_and_measurement.StopBridgeQuadratures
public import Papers.quantum_learning_and_measurement.ResetBridgeOutputUnitaryCut
public import Papers.quantum_learning_and_measurement.ResetBridgeOutputUnitary
public import Papers.quantum_learning_and_measurement.ResetBridgeOutputPhysical

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! A qubit at the identity with a doubled, nonzero commutator.
The single intervening cut distinguishes this instance from the worst case. -/

open Matrix Phase Phase.UnitaryMemory Phase.Operations
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.PaperWitness.QuantumOutput

open Reset.Output


/-- Abbreviation for `Fin 2`. -/
abbrev Q := Fin 2
/-- `H` is given by `!![1,0;0,-1]`. -/
def H (_ : Fin 1) : Mat Q := !![1,0;0,-1]
/-- `G` is given by `!![2,0;0,-2]`. -/
def G (_ : Fin 1) : Mat Q := !![2,0;0,-2]
/-- `f` is given by `exponential (fun i => Complex.I • H i)`. -/
def f := exponential (fun i => Complex.I • H i)

theorem hermitian (i : Fin 1) : (H i).IsHermitian ∧ (G i).IsHermitian := by
  constructor <;> unfold Matrix.IsHermitian <;> ext a b <;>
    fin_cases a <;> fin_cases b <;> norm_num [H,G]

theorem sensor : Sensor f (tangent H) := by
  apply exponential_sensor
  intro i
  rw [conjTranspose_smul,(hermitian i).1.eq]
  simp

theorem active :
    shifts G 0 (Matrix.single 0 1 1) 0 1 = 4 * Complex.I := by
  norm_num [shifts,infinitesimal,G,Q,Matrix.mul_apply,Fin.sum_univ_two,Matrix.single_apply,
      Matrix.vecMul,dotProduct]
  ring

theorem identity : UCP (LinearMap.id : Operation Q Q) := by
  refine ⟨rfl,?_⟩
  have he : Operations.choi (LinearMap.id : Operation Q Q) = choiOp (1 : Mat Q) := by
    ext ⟨a,b⟩ ⟨c,d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [Operations.choi,choiOp,choiKet,vecMulVec,Matrix.single_apply]
  rw [he]
  exact (unitary_channel _ (by simp)).1

theorem transforms : Transforms 2 H G := by
  refine ⟨_,identity, fun i => ⟨0,?_⟩⟩
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [G,H]

theorem realizes : Realizes 2 f (fixed Q) (shifts G) :=
  (fixed_requests 2 f _).mp ((unitary_iff sensor (by decide) (fun i => (hermitian i).1)
    (fun i => (hermitian i).2)).mpr transforms)

theorem feasible : Admissible 2 (tangent H) (fixed Q) (shifts G) :=
  (operation_iff sensor (by decide) fixed_left fixed_minimal).mp realizes

theorem register :
    ∃ Y, LabelFree 2 f (tangent H) (fixed Q) (shifts G) Y (Fin (bundle Y).rank) (Q × Q) ∧
      (bundle Y).rank ≤ 4 := by
  obtain ⟨Y,hy,hr⟩ := (operation_register sensor (by decide) fixed_left fixed_minimal).mp realizes
  exact ⟨Y,hy,hr.trans (by norm_num [Q])⟩

theorem budget :
    IsLeast {k | Sequential k 2 f LinearMap.id (shifts G)} 2 := by
  have h := (unitary_joint sensor (show 0 < (2:ℕ) by decide)
    (fun i => (hermitian i).1) (fun i => (hermitian i).2)).mpr transforms
  simpa only [Q,Fintype.card_fin] using unitary_least sensor (by decide)
    (fun i => (hermitian i).1) (fun i => (hermitian i).2) h

theorem two_levels : Physical (fun _ => 2) 2 f LinearMap.id (shifts G) :=
  (unitary_cut sensor (by decide) (fun i => (hermitian i).1)
    (fun i => (hermitian i).2)).mpr ⟨transforms,by intro j _; simp [Q]⟩

theorem four_in_general :
    ¬ (∀ (b : Type) [Fintype b] [DecidableEq b] (g : (Fin 1 → ℝ) → Mat Q)
      (A : Axis 1 → Mat Q) (T : Operation Q b) (D : Fin 1 → Operation Q b),
      Sensor g A → CPTP T → Joint 2 g T D → Physical (fun _ => 3) 2 g T D) := by
  rw [each_cut Q Q 1 (by decide)]
  intro h
  have bad := h 0 (by decide)
  norm_num [Q] at bad


end QuantumLearning.PaperWitness.QuantumOutput
end

end Papers.quantum_learning_and_measurement
