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

public import Papers.quantum_learning_and_measurement.PaperAuditRotationLengths

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Recovery of 99.99 percent of a list of any length
-/

noncomputable section
namespace QuantumLearning.PaperAudit.Rotations

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace Kronecker

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open QuantumLearning.GateTetra

open QuantumLearning.Reset.Ports

theorem every_list
    (A B : ℕ → Label → Mat GateTetra.Port) (hA : ∀ m j, Channel (A m j)) (hB : ∀ m j,
        Channel (B m j))
    (f g : ℕ → Label → ℝ) (hf : ∀ m j, f m j ∈ Icc (0 : ℝ) 0.000005)
    (hg : ∀ m j, g m j ∈ Icc (0 : ℝ) 0.000005) :
    let X := fun m j => atRate (A m) (f m) j ⊗ₖ atRate (B m) (g m) j
    (∀ m, admissibleOn single (built effect : Panel m)) ∧
    Tendsto (fun m => pass (X m) (built effect : Panel m) (m/10000)) atTop (𝓝 1) ∧
      ∀ p : ∀ m, Report m, (∀ m, runLab (p m)) →
        Tendsto (fun m => boxRate (p m) (atRate (A m) (f m)) (atRate (B m) (g m)) (m/10000))
          atTop (𝓝 0) := by
  have H := all_lengths (fun m => smaller_faults (A m) (B m) (hA m) (hB m)
    (f m) (g m) (hf m) (hg m)) (fun _ => by norm_num)
  refine ⟨fun _ => joint_list _,H.1,?_⟩
  intro p hp
  choose E he hl using fun m => lab_law (hp m)
  refine (H.2 E he).congr ?_
  intro m
  exact (hl m _ _ (channel _ (hA m) _ (hf m)) (channel _ (hB m) _ (hg m)) (m/10000)).symm

theorem percent {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    k ≤ n/10000 ↔ (99.99 : ℝ) ≤ 100 * (↑(n-k) : ℝ) / n := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hn), Nat.cast_sub hk,
      Nat.le_div_iff_mul_le (by decide : 0 < 10000)]
  have hh : k * 10000 ≤ n ↔ (k : ℝ) * 10000 ≤ n := by norm_cast
  rw [hh]
  constructor <;> intro h <;> linarith

end QuantumLearning.PaperAudit.Rotations

end

end Papers.quantum_learning_and_measurement
