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

public import Papers.quantum_learning_and_measurement.GateTetraPhysical

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A memory channel has the same first marginal as a pair of independent channels
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

open QuantumLearning.Reset.Ports


/-- `restored` is given by `(3:ℂ)⁻¹ • M.submatrix timesOne.symm timesOne.symm`. -/
def restored (M : Sq [level] ℂ) : Mat Port :=
  (3:ℂ)⁻¹ • M.submatrix timesOne.symm timesOne.symm

lemma earlier_restored (M : Sq [level] ℂ) : earlier (restored M) = M := by
  ext i j
  change (3:ℂ) * ((3:ℂ)⁻¹ * M i j) = M i j
  ring

lemma trace_step {X : Mat Port} :
    traceOut (earlier X) = (3:ℂ) • carry D (1:Sq [] ℂ) →
    traceOut X = 1 := by
  intro h
  ext i j
  have hh := congrFun (congrFun h (i,())) (j,())
  have ne : (3:ℂ) ≠ 0 := by norm_num
  rw [earlier,traceOut_smul,Matrix.smul_apply,Matrix.smul_apply,
    smul_eq_mul,smul_eq_mul,mul_right_inj' ne] at hh
  simpa [traceOut,timesOne,carry] using hh

lemma restore_channel {M : Sq [level] ℂ} (hm : Causal [level] M) : Channel (restored M) := by
  cases hm with
  | add h hp he =>
    cases h
    refine ⟨(hp.submatrix _).smul (by positivity), trace_step ?_⟩
    rw [earlier_restored]
    simpa only [level,show Fintype.card D = 3 from Fintype.card_fin _,Nat.cast_ofNat] using he

lemma matching_earlier {Z : Mat Space} (h : Causal turns (device Z)) :
    ∃ X Y : Mat Port, Channel X ∧ Channel Y ∧
        traceOut (device Z) = traceOut (device (X ⊗ₖ Y)) := by
  generalize ht : device Z = T at h
  cases h with
  | @add _ _ M _ hm _ he =>
    let X := restored M
    let Y := choiOp (1:Mat D)
    have hx := restore_channel hm
    have hy : Channel Y := unitary_channel _ (by simp)
    refine ⟨X,Y,hx,hy,?_⟩
    rw [he,← earlier_restored M]
    simp only [device,traceOut_smul]
    ext ⟨i,u⟩ ⟨j,v⟩
    have hs : (∑ d : D, Y (d,i) (d,j)) = (1:Mat D) i j := congrFun (congrFun hy.2 i) j
    simp only [X,earlier,times,timesOne,traceOut,Matrix.smul_apply,carry,
      kroneckerMap_apply,submatrix_apply,of_apply,Equiv.coe_fn_mk,smul_eq_mul]
    rw [← Finset.mul_sum,hs]
    rw [show Fintype.card level.output = 3 from Fintype.card_fin _, Nat.cast_ofNat]
    ring

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
