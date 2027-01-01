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

public import Papers.quantum_learning_and_measurement.StopBridgeCapacityFixedLaw
public import Papers.quantum_learning_and_measurement.StopBridgeFisher
public import Papers.quantum_learning_and_measurement.StopBridgeCovariance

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
variable {J : Fin h → Mat (Slots m D)} {A : Option (Fin r) → Mat D}
  {q μ : Fin h → ℝ} {G : Matrix (Fin h) (Fin r) ℝ} {V : Matrix (Fin h) (Fin h) ℝ}
theorem reproduce_labels (hu : Sensor f A) (ht : JointTester J) (hm : 0 < m)
    (hr : (recordFisher (outputLaw J f 0) (gradients (outputLaw J f))).rank = p) :
    ∃ T : Fin h → Mat (Slots m D), JointTester T ∧
      FixedRegister f m p (fun a θ => outputLaw T f θ a) ∧
      Matches (outputLaw J f 0) (gradients (outputLaw J f)) (outputLaw T f) := by
  obtain ⟨⟨W,_,N,hw,_,hn,he⟩,_⟩ := reproduce_fisher hu ht hm hr
  obtain ⟨T,hs,hf,hl⟩ := sensor_law hu hw hn m
  exact ⟨T,hs,hf,hl.symm ▸ he⟩

theorem reproduce_covariance (hu : Sensor f A) (hm : 0 < m)
    (hj : JointReports m f μ G V) :
    ∃ (l : ℕ) (T : Fin l → Mat (Slots m D)) (Y : Fin h → Fin l → ℝ),
    JointTester T ∧ FixedRegister f m G.rank (fun a θ => outputLaw T f θ a) ∧
    (∀ w, 0 < outputLaw T f 0 w) ∧ reportedMean (outputLaw T f) Y 0 = μ ∧
    reportedGain (outputLaw T f) Y = G ∧ reportedCov (outputLaw T f) Y = V ∧
    ∀ a i, HasDerivAt (fun t : ℝ => reportedMean (outputLaw T f) Y
      (Pi.single i t) a) (G a i) 0 := by
  obtain ⟨l,W,N,Y,hw,hn,he⟩ := (covariance_register_iff hu hm).mp hj
  obtain ⟨T,hs,hf,hl⟩ := sensor_law hu hw hn m
  refine ⟨l,T,Y,hs,hf,?_⟩
  rw [hl]
  exact he

theorem reproduce_physical (hu : Sensor f A)
    (hj : JointReports (ks.length + 1) f μ G V)
    (hk : ∀ k ∈ ks, G.rank ≤ k) : Reports f ks μ G V := by
  obtain ⟨l,T,Y,hs,hf,_,he⟩ := reproduce_covariance hu (Nat.succ_pos _) hj
  exact ⟨Fin l,inferInstance,T,Y,hs,hf.physical hk,he⟩

end Phase.MemorySchedule.Capacity
end

end Papers.quantum_learning_and_measurement
