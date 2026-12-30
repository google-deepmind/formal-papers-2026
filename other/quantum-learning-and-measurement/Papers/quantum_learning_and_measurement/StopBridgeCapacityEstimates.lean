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

public import Papers.quantum_learning_and_measurement.StopBridgeCapacityJoint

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
variable {m r h : ℕ} {f : Params r → Mat D} {A : Option (Fin r) → Mat D}
  {q μ : Fin h → ℝ} {G : Matrix (Fin h) (Fin r) ℝ} {V : Matrix (Fin h) (Fin h) ℝ}
/-- `Estimable` is given by `∃ (H : Type) (_ : Fintype H) (P : Params r → H → ℝ) (T : Fin h → H →
ℝ), Physical f ks (fun a θ => P θ a) ∧ reportedMean P T 0 = μ ∧ reportedGain P T = G ∧ reportedCov
P T = V`. -/
def Estimable (f : Params r → Mat D) (ks : List ℕ) (μ : Fin h → ℝ)
    (G : Matrix (Fin h) (Fin r) ℝ) (V : Matrix (Fin h) (Fin h) ℝ) : Prop :=
  ∃ (H : Type) (_ : Fintype H) (P : Params r → H → ℝ) (T : Fin h → H → ℝ),
    Physical f ks (fun a θ => P θ a) ∧ reportedMean P T 0 = μ ∧
    reportedGain P T = G ∧ reportedCov P T = V

theorem estimate_iff (hu : Sensor f A) :
    Estimable f ks μ G V ↔ Reports f ks μ G V := by
  constructor
  · rintro ⟨H,hH,P,T,hp,ha,hg,hv⟩
    obtain ⟨J,hj,he⟩ := hp.joint hu
    change outputLaw J f = P at he
    have hd := reported_derivative (Nat.succ_pos _) hj hu T
    rw [he,hg] at hd
    refine ⟨H,hH,J,T,hj,?_⟩
    rw [he]
    exact ⟨hp,ha,hg,hv,hd⟩
  rintro ⟨H,hH,J,T,_,hp,ha,hg,hv,_⟩
  exact ⟨H,hH,_,T,hp,ha,hg,hv⟩

theorem Estimable.joint (hu : Sensor f A) (h : Estimable f ks μ G V) :
    JointReports (ks.length+1) f μ G V := by
  obtain ⟨H,hH,J,T,hj,_,ha,hg,hv,_⟩ := (estimate_iff hu).mp h
  exact ⟨H,hH,J,T,hj,ha,hg,hv⟩

theorem covariance (hu : Sensor f A) (hk : ∀ k ∈ ks, G.rank ≤ k) :
    Estimable f ks μ G V ↔ ∃ ρ L, UnitaryMemory.Feasible (ks.length+1) A G V ρ L := by
  rw [← jointReports_iff_feasible (Nat.succ_pos _) hu]
  exact ⟨fun h => h.joint hu,fun h => (estimate_iff hu).mpr (reproduce_physical hu h hk)⟩

end Phase.MemorySchedule.Capacity
end

end Papers.quantum_learning_and_measurement
