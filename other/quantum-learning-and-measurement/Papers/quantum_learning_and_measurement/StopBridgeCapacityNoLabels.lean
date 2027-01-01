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

public import Papers.quantum_learning_and_measurement.StopBridgeCapacityRelabel

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open QuantumLearning.StopBridge
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.MemorySchedule.Capacity
open Phase.VectorMemory Phase.UnitaryMemory
open Phase.Radius

variable {A B D R ι Ω Θ : Type} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
  [Fintype ι] [Fintype Ω] {p k : ℕ} {ks : List ℕ}
variable {H : Type} [Fintype H] {m r h : ℕ}
  {f : Params r → Mat D} {W : Matrix (D × R) (Direction p) ℂ}
  {M : Matrix (Fin h) (Direction p) ℝ}
variable {J : Ω → Mat (Slots m D)} {A : Option (Fin r) → Mat D}
  {P : Ω → Params r → ℝ}
/-- `LocalRecord` is given by `(∀ y, Q y 0 = P y 0) ∧ ∀ y i, HasDerivAt (fun t : ℝ => Q y
(Pi.single i t)) (partialAtZero (P y) i) 0`. -/
def LocalRecord (P Q : Ω → Params r → ℝ) : Prop :=
  (∀ y, Q y 0 = P y 0) ∧
    ∀ y i, HasDerivAt (fun t : ℝ => Q y (Pi.single i t)) (partialAtZero (P y) i) 0

omit [Fintype Ω] in
theorem LocalRecord.derivative {Q : Ω → Params r → ℝ} (he : LocalRecord P Q)
    (y : Ω) (i : Fin r) : partialAtZero (Q y) i = partialAtZero (P y) i :=
  (he.2 y i).deriv

theorem LocalRecord.information {Q : Ω → Params r → ℝ} (he : LocalRecord P Q) :
    infoMatrix Q = infoMatrix P := by
  ext i j
  simp only [infoMatrix,Matrix.of_apply,he.derivative,he.1]

theorem record (hu : Sensor f A) (ht : JointTester J) (hm : 0 < m)
    (hr : (infoMatrix (fun y θ => outputLaw J f θ y)).rank = p) :
    ∃ T : Ω → Mat (Slots m D), JointTester T ∧
      FixedRegister f m p (fun y θ => outputLaw T f θ y) ∧
      LocalRecord (fun y θ => outputLaw J f θ y) (fun y θ => outputLaw T f θ y) := by
  let e := Fintype.equivFin Ω
  have hr' := (congrArg Matrix.rank (relabel_info (fun y θ => outputLaw J f θ y) e.symm)).trans hr
  obtain ⟨T,hT,hf,he⟩ := reproduce_labels hu (relabel_tester ht e.symm) hm hr'
  refine ⟨T ∘ e,relabel_tester hT e,relabel_register hf e,?_,?_⟩
  · intro y
    change outputLaw T f 0 (e y) = _
    rw [he.nominal]
    change outputLaw J f 0 (e.symm (e y)) = _
    rw [e.symm_apply_apply]
  intro y i
  have hd := he.diff i (e y)
  change HasDerivAt _ (partialAtZero (fun θ => outputLaw J f θ (e.symm (e y))) i) 0 at hd
  rw [e.symm_apply_apply] at hd
  exact hd

end Phase.MemorySchedule.Capacity
end

end Papers.quantum_learning_and_measurement
