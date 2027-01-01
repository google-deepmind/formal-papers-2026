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

public import Papers.quantum_learning_and_measurement.StopBridgeCapacityEquivalent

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
variable {P : Ω → Params p → ℝ}
theorem Physical.bound (h : Physical (Star.U p) ks P) :
    RegularLaw P ∧ traceFI P ≤ 4 * precision p ks := h.observed.bound

theorem Physical.variance (h : Physical (Star.U p) ks P) (hp : 0 < p)
    {T : Ω → Params p} (ht : LocallyUnbiased P T) :
    ∃ u, u ⬝ᵥ u = 1 ∧ (p:ℝ) / (4 * precision p ks) ≤ varianceAtZero P T u :=
  h.observed.variance hp ht

theorem Physical.strict (h : Physical (Star.U p) ks P) (hc : ∃ k ∈ ks, k < p) :
    traceFI P < 4 * (p * ((ks.length:ℝ)+1)^2) := h.observed.strict hc

theorem Physical.full_required (h : Physical (Star.U p) ks P)
    (ht : 4 * (p * ((ks.length : ℝ) + 1) ^ 2) ≤ traceFI P) :
    ∀ k ∈ ks, p ≤ k := h.observed.full_required ht

theorem necessity (hp : 0 < p) (m : ℕ) :
    ∃ (H : Type) (_ : Fintype H) (J : H → Mat (Slots (m+1) (Direction p))),
      JointTester J ∧ (infoMatrix (fun a θ => outputLaw J (Star.U p) θ a)).rank = p ∧
      ∀ {ks : List ℕ}, ks.length = m →
      ∀ {Ω : Type} [Fintype Ω] {P : Ω → Params p → ℝ}, Physical (Star.U p) ks P →
      infoMatrix P = infoMatrix (fun a θ => outputLaw J (Star.U p) θ a) → ∀ k ∈ ks, p ≤ k := by
  obtain ⟨H,hH,J,hj,hr,hn⟩ := Star.necessity hp m
  refine ⟨H,hH,J,hj,hr,?_⟩
  intro ks hk Ω _ P h
  exact hn hk h.observed

end Phase.MemorySchedule.Capacity
end

end Papers.quantum_learning_and_measurement
