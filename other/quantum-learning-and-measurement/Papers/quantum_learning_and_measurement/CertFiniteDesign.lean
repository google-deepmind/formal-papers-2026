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

public import Papers.quantum_learning_and_measurement.CertFiniteMixture

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Explicit weighted two-design in each finite dimension
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker

variable {D : Type} [Fintype D] [DecidableEq D]

theorem design [Nonempty D] : TwoDesign (prob (D := D)) direction := by
  refine ⟨prob_nonneg,prob_total,?_,mixture⟩
  rintro (i | x)
  · exact basis_unit i
  · exact flat_unit x

theorem design_exists (hd : 2 ≤ Fintype.card D) :
    ∃ (m : ℕ) (p : Fin m → ℝ) (v : Fin m → Col D), TwoDesign p v := by
  let : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  let e := (Fintype.equivFin (D ⊕ Draw D)).symm
  refine ⟨_,fun i => prob (e i),fun i => direction (e i),
    fun i => prob_nonneg (e i),(Equiv.sum_comp e prob).trans prob_total,
    fun i => (design (D := D)).unit (e i),?_⟩
  intro i j k l
  exact (Equiv.sum_comp e (fun x => (prob x : ℂ) * (project (direction x) i j *
    project (direction x) k l))).trans (mixture i j k l)

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
