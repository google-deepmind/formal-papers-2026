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

public import Papers.quantum_learning_and_measurement.CertFiniteKill

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One affine Kraus family with maximal channel separation
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker

open UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix InnerProductSpace
variable {D : Type} [Fintype D] [DecidableEq D]

variable {A Y X : Mat D}

theorem noise_exists (hd : 2 ≤ Fintype.card D) :
    ∃ E : Mat D, ∀ z : ℂ, ‖z‖ = 1 → ∃ C : Mat (D × D),
      Channel C ∧ 1 ≤ echoHalfDiamond C (choiOp 1) ∧
        choiOp ((3:ℂ)⁻¹ • (z • (1:Mat D) + E)) ≤ C := by
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card D by omega)
  obtain ⟨b,hb⟩ := Fintype.exists_ne_of_one_lt_card hd a
  have h := Ne.symm hb
  refine ⟨off a b,?_⟩
  intro z hz
  have hx := probe_unit h (z := -z) (by rw [norm_neg,hz])
  have ht : (project (probe a b z)).trace = 1 := by
    rw [outer_trace,probe_unit h hz,Complex.ofReal_one]
  have ht' : (project (probe a b (-z))).trace = 1 := by
    rw [outer_trace,hx,Complex.ofReal_one]
  obtain ⟨hc,hh⟩ := fill_channel (branch_norm a b hz) (outer_pos _) ht
  exact ⟨_,hc,separated _ (outer_pos _) ht' (project_idem hx) ht
    (probe_zero h hz) (noise_zero h hz),hh⟩

theorem qubit_noise (hd : Fintype.card D = 2) :
    ∃ E : Mat D, ∀ z : ℂ, ‖z‖ = 1 → ∃ C : Mat (D × D),
      Channel C ∧ 1 ≤ echoHalfDiamond C (choiOp 1) ∧
        choiOp ((3:ℂ)⁻¹ • (z • (1:Mat D) + E)) ≤ C :=
  noise_exists hd.ge

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
