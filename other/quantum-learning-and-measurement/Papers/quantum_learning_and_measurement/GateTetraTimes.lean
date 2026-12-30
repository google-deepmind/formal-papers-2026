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

public import Papers.quantum_learning_and_measurement.GateTetraBipolar
public import Papers.quantum_learning_and_measurement.ResetBridgeCombCausal

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Relating the two-call ordering to ordinary deterministic processes
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

open QuantumLearning.Reset.Ports

/-- Abbreviation for `⟨⟨D⟩,⟨D⟩⟩`. -/
abbrev level : QuantumLearning.CombFactor.Port := ⟨⟨D⟩,⟨D⟩⟩
/-- Abbreviation for `[level,level]`. -/
abbrev turns := [level,level]
/-- Abbreviation for `history [level]`. -/
abbrev headReg := history [level]
/-- Abbreviation for `history turns`. -/
abbrev fullReg := history turns

/-- `times` in relating the two-call ordering to ordinary deterministic processes. -/
def times : fullReg ≃ Space where
  toFun t := ((t.2.2.1,t.2.2.2.1),(t.1,t.2.1))
  invFun i := (i.2.1,i.2.2,i.1.1,i.1.2,())
  left_inv _ := rfl
  right_inv _ := rfl

/-- `timesOne` in relating the two-call ordering to ordinary deterministic processes. -/
def timesOne : headReg ≃ Port where
  toFun t := (t.1,t.2.1)
  invFun i := (i.1,i.2,())
  left_inv _ := rfl
  right_inv _ := rfl

/-- `device` is given by `(9:ℂ) • X.submatrix times times`. -/
def device (X : Mat Space) : Sq turns ℂ := (9:ℂ) • X.submatrix times times
/-- `earlier` is given by `(3:ℂ) • X.submatrix timesOne timesOne`. -/
def earlier (X : Mat Port) : Sq [level] ℂ := (3:ℂ) • X.submatrix timesOne timesOne

lemma earlier_causal {X : Mat Port} (h : Channel X) : Causal [level] (earlier X) := by
  apply Causal.add Causal.start
  · exact (h.1.submatrix _).smul (by norm_num)
  rw [earlier,traceOut_smul]
  change (3:ℂ) • _ = ((Fintype.card D:ℕ):ℂ) • _
  rw [show Fintype.card D = 3 from Fintype.card_fin _,Nat.cast_ofNat]
  congr 1
  ext ⟨i,⟨⟩⟩ ⟨j,⟨⟩⟩
  have hh := congrFun (congrFun h.2 i) j
  simpa [traceOut,timesOne,carry] using hh

lemma device_psd {Z : Mat Space} (h : Z.PosSemidef) : (device Z).PosSemidef :=
  (h.submatrix _).smul (by norm_num)

lemma pair_causal {X Y : Mat Port} (hx : Channel X) (hy : Channel Y) :
    Causal turns (device (X ⊗ₖ Y)) := by
  apply Causal.add (p:=level) (earlier_causal hx) (device_psd (hx.1.kronecker hy.1))
  rw [device,traceOut_smul]
  change (9:ℂ) • _ = ((Fintype.card D:ℕ):ℂ) • _
  rw [show Fintype.card D = 3 from Fintype.card_fin _,Nat.cast_ofNat]
  ext ⟨i,u⟩ ⟨j,v⟩
  have he : (∑ d : D, Y (d,i) (d,j)) = (1:Mat D) i j := congrFun (congrFun hy.2 i) j
  simp only [earlier,times,timesOne,traceOut,Matrix.smul_apply,carry,
    kroneckerMap_apply,submatrix_apply,of_apply,Equiv.coe_fn_mk,smul_eq_mul]
  rw [← Finset.mul_sum,he]
  ring

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
