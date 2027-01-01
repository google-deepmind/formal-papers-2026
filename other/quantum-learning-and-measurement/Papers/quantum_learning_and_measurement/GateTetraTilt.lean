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

public import Papers.quantum_learning_and_measurement.GateTetraFault

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A product weight for the number of incorrect labels
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

open _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

variable {n : ℕ} {X : Label → Mat Space} {s t : ℝ}

/-- `errors` is given by `(Finset.univ.filter (fun i => g i ≠ k i)).card`. -/
def errors (g k : Answers n) := (Finset.univ.filter (fun i => g i ≠ k i)).card

/-- `tilt` is given by `if j = k then 1 else t`. -/
def tilt (t : ℝ) (j k : Label) : ℝ := if j = k then 1 else t

/-- `weightedCalls` is given by `∑ k, tilt t g k • X k`. -/
def weightedCalls (X : Label → Mat Space) (t : ℝ) (g : Label) :=
  ∑ k, tilt t g k • X k

lemma tilted_power (g k : Answers n) (t : ℝ) :
    (∏ i, tilt t (g i) (k i)) = t ^ errors g k := by
  rw [errors,← Finset.prod_const,Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : g i = k i <;> simp [tilt,h]

lemma weighted_ensemble (X : Label → Mat Space) (t : ℝ) (g : Answers n) :
    built (weightedCalls X t) g =
      ∑ k : Answers n, t ^ errors g k • built X k := by
  have hh (k : Answers n) : t ^ errors g k • built X k =
      Stream.tensor (fun i => tilt t (g i) (k i) • X (k i)) := by
    rw [Stream.tensor_smul,tilted_power]
    rfl
  simp_rw [hh]
  ext x y
  simp only [built,weightedCalls,Matrix.sum_apply,Stream.tensor_apply]
  exact Fintype.prod_sum (κ:=fun _ : Fin n => Label)
    (fun i k => (tilt t (g i) k • X k) (x i) (y i))

lemma weighted_psd (h : channelFault X s) (ht : 0 ≤ t) (g : Label) :
    (weightedCalls X t g).PosSemidef := by
  apply Matrix.nonneg_iff_posSemidef.mp
  exact Finset.sum_nonneg fun k _ => ((fault_pos h k).smul
    (show 0 ≤ tilt t g k by unfold tilt; split <;> first | exact ht | norm_num)).nonneg

lemma weighted_decompose (X : Label → Mat Space) (t : ℝ) (g : Label) :
    weightedCalls X t g = t • (∑ k, X k) + (1-t) • X g := by
  have he (k : Label) : tilt t g k • X k =
      t • X k + (if g = k then (1-t) • X k else 0) := by
    by_cases h : g = k
    · subst k; simp [tilt,← add_smul]
    · simp [tilt,h]
  simp only [weightedCalls,he,Finset.sum_add_distrib,← Finset.smul_sum,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
