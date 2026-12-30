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

public import Papers.quantum_learning_and_measurement.GateTetraAccuracy

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Replacing either call with an arbitrary channel and an explicit million-device bound
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker


variable {X : Label → Mat Space} {s : ℝ}

/-- `mixed` is given by `a • choiOp (gate j) + (1-a) • E`. -/
def mixed (j : Label) (E : Mat Port) (a : ℝ) : Mat Port :=
  a • choiOp (gate j) + (1-a) • E

lemma mixed_valid (j : Label) {E : Mat Port} (h : Channel E) {a : ℝ}
    (ha : 0 ≤ a) (hb : a ≤ 1) : Channel (mixed j E a) := by
  have hu := unitary_channel _ (gate_valid j)
  refine ⟨(hu.1.smul ha).add (h.1.smul (sub_nonneg.mpr hb)),?_⟩
  have traceOut_add (C D : Mat Port) : traceOut (C+D) = traceOut C + traceOut D := by
    ext i k; simp [traceOut, Finset.sum_add_distrib]
  rw [mixed,← Complex.coe_smul,← Complex.coe_smul,traceOut_add,traceOut_smul,traceOut_smul,
    hu.2,h.2,← add_smul,← Complex.ofReal_add,add_sub_cancel,Complex.ofReal_one,one_smul]

lemma mixed_dominates (j : Label) {E : Mat Port} (h : Channel E) {a : ℝ}
    (hb : a ≤ 1) : a • choiOp (gate j) ≤ mixed j E a :=
  le_add_of_nonneg_right (h.1.smul (sub_nonneg.mpr hb)).nonneg

theorem independent_faults (A B : Label → Mat Port)
    (hA : ∀ j, Channel (A j)) (hB : ∀ j, Channel (B j))
    {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) :
    channelFault (fun j => mixed j (A j) a ⊗ₖ mixed j (B j) a) (a*a) := by
  refine ⟨mul_nonneg ha ha, (mul_le_of_le_one_right ha hb).trans hb, fun j => ?_⟩
  have hf := mixed_valid j (hA j) ha hb
  have hg := mixed_valid j (hB j) ha hb
  have hd := Matrix.le_iff.mp (mixed_dominates j (hA j) hb)
  have he := Matrix.le_iff.mp (mixed_dominates j (hB j) hb)
  refine ⟨⟨_,_,hf,hg,rfl⟩,?_⟩
  have hl := hd.kronecker hg.1
  have hr := ((unitary_channel _ (gate_valid j)).1.smul ha).kronecker he
  have sub_kronecker (U V W : Mat Port) : (U - V) ⊗ₖ W = U ⊗ₖ W - V ⊗ₖ W := by
    ext; simp [sub_mul]
  have kronecker_sub (U V W : Mat Port) : U ⊗ₖ (V - W) = U ⊗ₖ V - U ⊗ₖ W := by
    ext; simp [mul_sub]
  rw [sub_kronecker] at hl
  rw [kronecker_sub] at hr
  apply le_trans _ (Matrix.le_iff.mpr hl)
  have heq : (a*a) • guess j = (a • choiOp (gate j)) ⊗ₖ (a • choiOp (gate j)) := by
    ext i k
    simp only [guess,Matrix.smul_apply,kroneckerMap_apply,Complex.real_smul,
      Complex.ofReal_mul]
    ring
  rw [heq]
  exact Matrix.le_iff.mpr hr

private lemma bounded_targets (h : channelFault X s) (hs : 0.99999 ≤ s)
    (m : ℕ) (u v : ℝ) (hu : u ≤ 1 - (0.56 : ℝ) ^ m) (hv : (0.93 : ℝ) ^ m < v) :
    (u ≤ pass X (built effect : Panel (10000*m)) m) ∧
    ∀ E : Panel (10000*m), admissibleOn memory E → pass X E m < v :=
  ⟨hu.trans (joint_accuracy h hs m),fun _ he => (ordinary_accuracy h hs m he).trans_lt hv⟩

theorem million (h : channelFault X s) (hs : 0.99999 ≤ s) :
    (1 - 7 / (10:ℝ)^26 ≤ pass X (built effect : Panel (10000*100)) 100) ∧
    ∀ E : Panel (10000*100), admissibleOn memory E → pass X E 100 < 0.001 :=
  bounded_targets h hs 100 (1 - 7 / (10:ℝ)^26) 0.001 (by norm_num) (by norm_num)

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
