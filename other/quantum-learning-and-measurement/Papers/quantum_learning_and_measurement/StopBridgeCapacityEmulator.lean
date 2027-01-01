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

public import Papers.quantum_learning_and_measurement.StopBridgeCapacitySurvival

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
variable {H : Type} [Fintype H] {r t s : ℕ}
  {f : Params r → Mat D} {W : Matrix (D × R) (Direction p) ℂ}
  {X : H → Params r → Direction t → ℂ}
variable {h : ℕ} {μ : Fin h → ℝ} {G : Matrix (Fin h) (Fin r) ℝ}
  {V : Matrix (Fin h) (Fin h) ℝ} {A : Option (Fin r) → Mat D}

/-- `Reports` has type `Prop` in the companion construction. -/
def Reports (f : Params r → Mat D) (ks : List ℕ) (μ : Fin h → ℝ)
    (G : Matrix (Fin h) (Fin r) ℝ) (V : Matrix (Fin h) (Fin h) ℝ) : Prop :=
  ∃ (H : Type) (_ : Fintype H) (J : H → Mat (Slots (ks.length+1) D)) (T : Fin h → H → ℝ),
    JointTester J ∧ Physical f ks (fun a θ => outputLaw J f θ a) ∧
    reportedMean (outputLaw J f) T 0 = μ ∧ reportedGain (outputLaw J f) T = G ∧
    reportedCov (outputLaw J f) T = V ∧ ∀ a i,
    HasDerivAt (fun x : ℝ => reportedMean (outputLaw J f) T (Pi.single i x) a) (G a i) 0

theorem realize (hu : Sensor f A) (hs : ScheduleReports f p ks μ G V) :
    Reports f ks μ G V := by
  obtain ⟨H,hH,W,Y,T,hw,hy,_,ha,hg,hv,hd⟩ := hs
  have hj' := hy.joint hu hw
  rw [List.length_append,List.length_singleton] at hj'
  obtain ⟨J,hj,he⟩ := hj'
  refine ⟨_,_,J,T,hj,?_⟩
  rw [he]
  exact ⟨controlled_physical hw hu.unitary hy,ha,hg,hv,hd⟩

theorem emulate (hu : Sensor f A) (ks : List ℕ) (hp : 0 < p) (hr : G.rank = p)
    (hj : JointReports (ks.length + 1) f μ G V) :
    ∃ C, Reports f ks μ G C ∧ (multiplier p ks • V - C).PosSemidef := by
  obtain ⟨C,hc,hv⟩ := schedule_emulate hu ks hp hr hj
  exact ⟨C,realize hu hc,hv⟩

end Phase.MemorySchedule.Capacity
end

end Papers.quantum_learning_and_measurement
