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

public import Papers.quantum_learning_and_measurement.StopBridgeCapacityThreshold
public import Papers.quantum_learning_and_measurement.StopBridgeCapacityUniversal
public import Papers.quantum_learning_and_measurement.StopBridgeSharp
public import Papers.quantum_learning_and_measurement.StopBridgeReplica

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! Two calls to the star sensor with two independent directions. A register with
three levels suffices. Reducing it to two makes the sharp multiplier exceed one. -/

open Matrix Phase Phase.UnitaryMemory Phase.VectorMemory Phase.MemorySchedule
open Phase.MemorySchedule.Capacity Phase.Radius
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.PaperWitness.Register

open CombFactor StopBridge


/-- `target` is given by `![1,-1]`. -/
def target : Params 2 := ![1,-1]
/-- Abbreviation for `Star.benchmark 2 2`. -/
abbrev V := Star.benchmark 2 2
/-- Abbreviation for `(1 : Matrix (Fin 2) (Fin 2) ℝ)`. -/
abbrev G := (1 : Matrix (Fin 2) (Fin 2) ℝ)

theorem rank_two : G.rank = 2 := by simp [G]

theorem witness : JointReports 2 (Star.U 2) target G V :=
  Star.joint (by decide) 1 target

theorem feasible : ∃ ρ L, UnitaryMemory.Feasible 2 (Star.A 2) G V ρ L :=
  (jointReports_iff_feasible (by decide) (Star.sensor 2)).mp witness

theorem full : Reports (Star.U 2) [2] target G V :=
  (covariance_threshold [2] (show 0 < (2:ℕ) by decide)).mpr
    (by simp) (Star.sensor 2) rank_two witness

theorem estimated : Estimable (Star.U 2) [2] target G V :=
  (Capacity.covariance (Star.sensor 2) (ks := [2]) (G := G)
    (by simp)).mpr feasible

theorem price : 1 < multiplier 2 [1] := by
  have h := precision_upper 2 [1]
  have n : precision 2 [1] ≠ (2:ℕ) * (([1].length:ℝ)+1)^2 :=
    fun e => (by simp : ¬ ∀ k ∈ [1], 2 ≤ k) ((lossless_iff 2 [1]).mp e)
  rw [multiplier,lt_div_iff₀ (precision_pos (by decide) _),one_mul,
    Nat.cast_add,Nat.cast_one]
  exact lt_of_le_of_ne h n

theorem compressed :
    ∃ C, Estimable (Star.U 2) [1] target G C ∧ (multiplier 2 [1] • V - C).PosSemidef :=
  (Capacity.schedule (show 0 < (2:ℕ) by decide) [1]).1 (Star.sensor 2) rank_two witness

theorem loss : ¬ Capacity.Compatible [1] target 1 :=
  (Capacity.sharp (show 0 < (2:ℕ) by decide) [1] target).2.2 1 price

theorem classical_loss : ¬ Star.Compatible [1] target 1 :=
  (Star.sharp (show 0 < (2:ℕ) by decide) [1] target).2.2 1 price

theorem insufficient : ¬ Sufficient [1] 2 := by
  rw [Capacity.threshold]
  simp

theorem sufficient : Sufficient [2] 2 := (Capacity.threshold [2] 2).mpr (by simp)

/-- Abbreviation for `Direction 2`. -/
abbrev Model := Direction 2
/-- Abbreviation for `H → Mat (Slots 2 Model)`. -/
abbrev Experiment (H : Type) := H → Mat (Slots 2 Model)
/-- `outputs` is given by `fun y θ => outputLaw J (Star.U 2) θ y`. -/
def outputs {H : Type} (J : Experiment H) := fun y θ => outputLaw J (Star.U 2) θ y

theorem active :
    ∃ (H : Type) (_ : Fintype H) (J : Experiment H), JointTester J ∧
      (infoMatrix (outputs J)).rank = 2 := by
  obtain ⟨H,_,J,_,hj,_,_,hi⟩ := Star.record (show 0 < (2:ℕ) by decide) [2]
  have h : 0 < (4*(precision 2 [2] / (2:ℕ)) : ℝ) :=
    mul_pos (by norm_num) (div_pos (precision_pos (by decide) _) (by norm_num))
  refine ⟨H,_,J,hj,?_⟩
  exact (congrArg Matrix.rank hi).trans ((Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero h.ne')).trans rank_two)

theorem record_witness :
    ∃ (H : Type) (_ : Fintype H) (J T : Experiment H),
      JointTester J ∧ JointTester T ∧ FixedRegister (Star.U 2) 2 2 (outputs T) ∧
      LocalRecord (outputs J) (outputs T) ∧ (infoMatrix (outputs T)).rank = 2 := by
  obtain ⟨H,_,J,hj,hi⟩ := active
  obtain ⟨T,ht,hr,hl⟩ := Capacity.record (Star.sensor 2) hj (by decide) hi
  exact ⟨H,_,J,T,hj,ht,hr,hl,(congrArg Matrix.rank hl.information).trans hi⟩

theorem indicator :
    ∃ (h : ℕ) (q : Fin h → ℝ) (R : Matrix (Fin h) (Fin 2) ℝ),
      (recordFisher q R).rank = 2 ∧ (∀ y, 0 ≤ q y) ∧ (∑ y, q y = 1) ∧
      (∀ i, ∑ y, R y i = 0) ∧
      ∃ ρ L, UnitaryMemory.Feasible 2 (Star.A 2) R (indicatorCov q) ρ L := by
  obtain ⟨H,_,J,hj,hi⟩ := active
  let e := (Fintype.equivFin H).symm
  have hr := relabel_tester hj e
  have hm := matches_joint (Star.sensor 2) (show 0 < (2:ℕ) by decide) hr
  have hk := (joint_record_iff (Star.sensor 2) (show 0 < (2:ℕ) by decide)).mp ⟨_,hr,hm⟩
  exact ⟨_,_,_,(congrArg Matrix.rank (relabel_info (outputs J) e)).trans hi,hk⟩


end QuantumLearning.PaperWitness.Register
end

end Papers.quantum_learning_and_measurement
