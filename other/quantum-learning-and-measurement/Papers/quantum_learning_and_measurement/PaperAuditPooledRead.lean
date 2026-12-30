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

public import Papers.quantum_learning_and_measurement.PaperAuditPooledMetric

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Controlling the terminal score on a four-label register
-/

noncomputable section
namespace QuantumLearning.GateTetra.Pooled

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

/-- `uniform` is given by `Matrix.of fun _ _ => 1/4`. -/
def uniform : Mat Label := Matrix.of fun _ _ => 1/4

lemma flat : Projector uniform := by
  constructor
  · ext g k; simp [uniform]
  ext g k
  simp only [uniform,Matrix.mul_apply,of_apply,Label,Fin.sum_univ_four]
  norm_num

lemma point (g : Label) : Projector (GateTetra.P g) := by
  refine ⟨(valid_P g).isHermitian.eq,?_⟩
  ext j k
  rw [GateTetra.P,diagonal_mul_diagonal]
  simp only [diagonal_apply]
  split_ifs <;> simp

lemma overlap_point (g : Label) : uniform * GateTetra.P g * uniform = (1/4 : ℝ) • uniform := by
  ext i j
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem g (Finset.mem_univ _)]
  · rw [GateTetra.P,mul_diagonal]
    norm_num [uniform,Complex.real_smul]
  intro k _ hk
  rw [GateTetra.P,mul_diagonal]
  simp [hk]

/-- `value` is given by `charge uniform k`. -/
def value (k : ℕ) := charge uniform k
/-- `terminal` is given by `readout (GateTetra.P g)`. -/
def terminal (g : Label) := readout (GateTetra.P g)

theorem read (g : Label) (k : ℕ) : terminal g ≤ value k :=
  final_charge flat (point g) (overlap_point g) k

theorem read_psd (g : Label) : (terminal g).PosSemidef :=
  ((show (1 : Mat Label).PosSemidef from Matrix.PosSemidef.one).smul
    (show 0 ≤ score by norm_num [score])).add
    ((valid_P g).smul (show 0 ≤ 1-score by norm_num [score]))

lemma read_apply (g i j : Label) : terminal g i j =
    if i = j then if i = g then (1:ℂ) else (score : ℂ) else 0 := by
  simp only [terminal,readout,GateTetra.P,Matrix.add_apply,Matrix.smul_apply,
    Matrix.one_apply,diagonal_apply,Complex.real_smul]
  split_ifs <;> push_cast <;> ring

end QuantumLearning.GateTetra.Pooled
end

end Papers.quantum_learning_and_measurement
