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

public import Papers.quantum_learning_and_measurement.GateTetraTimes

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The common upper bound is implemented by an ordinary two-turn channel with memory
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

open QuantumLearning.Reset.Ports

/-- `ordinary` is given by `(9:ℂ) • F.submatrix times.symm times.symm`. -/
def ordinary (F : Sq turns ℂ) : Mat Space :=
  (9:ℂ) • F.submatrix times.symm times.symm

lemma duality (F : Sq turns ℂ) (X : Mat Space) :
    (ordinary F * X).trace = (device X * F).trace := by
  rw [trace_mul_comm,ordinary,device,Matrix.mul_smul,Matrix.smul_mul,trace_smul,trace_smul]
  have he : X = (X.submatrix times times).submatrix times.symm times.symm := by
    ext; rfl
  congr 1
  conv_lhs => rw [he,submatrix_mul_equiv]
  exact times.symm.sum_comp fun i => (X.submatrix times times * F) i i

/-- `coreMap` is given by `(i.2,i.1.1,i.1.2,())`. -/
def coreMap (i : Core) : D × headReg.basis := (i.2,i.1.1,i.1.2,())

lemma ordinary_lift (Y : Mat (D × headReg.basis)) :
    ordinary (carry D Y) = lift ((9:ℂ) • Y.submatrix coreMap coreMap) := by
  ext i j
  simp only [ordinary,Matrix.smul_apply,submatrix_apply,times,Equiv.coe_fn_symm_mk,
    carry,kroneckerMap_apply,Matrix.one_apply,lift,of_apply,coreMap,smul_eq_mul]
  split <;> simp

lemma ordered_of_tester {F : Sq turns ℂ} (h : tester (portSpace turns) F) :
    Ordered (ordinary F) := by
  refine ⟨(h.1.submatrix _).smul (by norm_num),fun X Y hx hy => ?_,?_⟩
  · rw [duality]
    exact h.2 _ (pair_causal hx hy).affine
  have he := portTester_last (p:=level) (P:=[level]) (by decide) h
  rw [he]
  exact ⟨_,ordinary_lift _⟩

theorem physical {Z : Mat Space} (h : memory Z) :
    Causal turns (device Z) ∧
    ∃ c : Circuit turns, ∀ z, c.ValidAt z ∧ c.scaled z = device Z := by
  have ha : inputDim turns ≠ 0 := by decide
  have hb : outputDim turns ≠ 0 := by decide
  have hp : Causal turns (device Z) := by
    apply (Causal.iff_affine ha hb).mpr
    apply deterministic_of_tests (portSpace_traceless _) (device_psd h.1)
    intro F hF
    rw [rp,← duality]
    exact h.2 _ (ordered_of_tester hF)
  exact ⟨hp,(Causal.realized ha hb).mp hp⟩

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
