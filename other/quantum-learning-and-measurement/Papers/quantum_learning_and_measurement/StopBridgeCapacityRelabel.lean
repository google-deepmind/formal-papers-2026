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

public import Papers.quantum_learning_and_measurement.StopBridgeCapacityRecord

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
theorem relabel_tester (ht : JointTester J) (e : ι ≃ Ω) :
    JointTester (J ∘ e) := by
  refine ⟨fun i => ht.positive _,?_⟩
  intro C hc
  rw [show (∑ i, (J ∘ e) i) = ∑ y, J y from e.sum_comp J]
  exact ht.normalized C hc

theorem relabel_register (h : FixedRegister f m p P) (e : ι ≃ Ω) :
    FixedRegister f m p (P ∘ e) := by
  obtain ⟨ρ,C,N,hρ,ht,hc,hn,he⟩ := h
  refine ⟨ρ,C,N ∘ e,hρ,ht,hc,⟨fun i => hn.positive _,?_⟩,fun i => he _⟩
  exact (e.sum_comp N).trans hn.total

theorem relabel_info (P : Ω → Params r → ℝ) (e : Fin h ≃ Ω) :
    recordFisher (fun i => P (e i) 0) (gradients (fun θ i => P (e i) θ)) =
      infoMatrix P := by
  ext i j
  exact e.sum_comp (fun y => partialAtZero (P y) i * partialAtZero (P y) j / P y 0)

end Phase.MemorySchedule.Capacity
end

end Papers.quantum_learning_and_measurement
