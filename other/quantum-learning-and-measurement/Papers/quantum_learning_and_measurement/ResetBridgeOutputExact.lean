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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputReduce

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module MeasureTheory Filter
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Output
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory
    _root_.Papers.quantum_learning_and_measurement.Phase.Operations
  _root_.Papers.quantum_learning_and_measurement.Phase.EchoMemory

variable {n a b d h e r ω ι κ : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype d] [DecidableEq d] [Fintype h] [DecidableEq h] [Fintype e] [DecidableEq e]
  [Fintype r] [DecidableEq r] [Fintype ω] [Fintype ι] [Fintype κ]
  {m p budget : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Axis p → Mat n}
  {N : Matrix (b × e) a ℂ} {D : Fin p → Operation a b} {Φ : Operation n a}
  {Y : Images p a (b × e)} {K : Matrix (b × h) (Slots m n × a) ℂ}
variable {R : Paths n a b ω m} {Q : Fin m → Mat n}
variable {cap : ℕ → ℕ}
variable {W : Type} [MeasurableSpace W] {μ : Measure W} [IsProbabilityMeasure μ]
  {L : Action n a b ι} {P : W → Action n a b ι}
variable {S : Schedule n a b m}

theorem Broad.finite (hs : Broad n b cap S) :
    ∃ (ω : Type) (_ : Fintype ω) (R : Paths n a b ω m), Layout n b cap R ∧
      result R = S := by
  obtain ⟨κ,_,z,hd⟩ := detecting n m
  obtain ⟨ω,_,R,hr,he⟩ := hs.reduce z
  refine ⟨ω,inferInstance,R,hr,?_⟩
  funext Q
  let u : Option κ → Fin m → Mat n := fun i => i.elim Q z
  obtain ⟨η,_,L,hl,hq⟩ := hs.reduce u
  have ht := hd a b cap ω η R L hr hl fun i => (he i).trans (hq (some i)).symm
  rw [ht]
  exact hq none

theorem Broad.experiment (hs : Broad n b cap S) :
    ∃ F : Operation (Slots m n) (b × a), Radius.Slot.Experiment F ∧
      ∀ Q : Fin m → Mat n, F (tensor (fun j => choiOp (Q j))) = S Q := by
  obtain ⟨_,_,R,hr,rfl⟩ := hs.finite
  have ht := hr.runs (bounded _ _)
  exact ⟨_,transfer_experiment ht,fun Q => (transfer_pure ht Q).trans (picture_paths _)⟩

/-- `Physical` is given by `∃ S : Schedule n a b m, Broad n b cap S ∧ Local f T D (fun V => S (fun
_ => V))`. -/
def Physical (cap : ℕ → ℕ) (m : ℕ) (f : (Fin p → ℝ) → Mat n)
    (T : Operation a b) (D : Fin p → Operation a b) :=
  ∃ S : Schedule n a b m,
    Broad n b cap S ∧ Local f T D (fun V => S (fun _ => V))

theorem Physical.finite {T : Operation a b} (hp : Physical cap m f T D) :
    Spec cap m f T D := by
  obtain ⟨S,hs,ht⟩ := hp
  obtain ⟨ω,_,R,hr,rfl⟩ := hs.finite
  exact ⟨ω,inferInstance,R,hr,ht⟩

theorem Physical.joint {T : Operation a b} (hp : Physical cap m f T D) :
    Joint m f T D := (hp.finite.sequential (bounded _ _)).joint

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
