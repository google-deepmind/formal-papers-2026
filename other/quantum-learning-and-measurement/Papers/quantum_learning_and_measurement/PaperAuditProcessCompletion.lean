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

public import Papers.quantum_learning_and_measurement.PaperAuditProcessPlace

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A single dual majorant for a finite ensemble
-/

noncomputable section
namespace QuantumLearning.ProcessReading

open _root_.Papers.quantum_learning_and_measurement.Phase Matrix Set Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate


variable {D L : Type} [Fintype D] [DecidableEq D] [Fintype L]
    {V : Submodule ℝ (Mat D)}

variable [DecidableEq L]

omit [DecidableEq L] in
/-- Every ordinary success bound gives one positive completion for all labels. -/
theorem completion [Nonempty L] (hv : traceless V) {A : L → Mat D} {c : ℝ}
    (ha : ∀ i, (A i).PosSemidef) (hc : c ∈ upperBounds (values V A)) :
    ∃ B : Mat D, B.PosSemidef ∧ (∀ i, (B - A i).PosSemidef) ∧
      ∀ F, tester V F → rp B F = c := by
  classical
  obtain ⟨R, hR, hr⟩ := positive_trace_representation (slab L V) (slab_one hv)
    (slack A c) (slack_nonneg ha hc)
  let i : L := Classical.arbitrary _
  have hr' (j : L) : (R.blockDiag j).PosSemidef := hR.submatrix (fun d => (d,j))
  have same (j : L) : A i + R.blockDiag i = A j + R.blockDiag j := by
    apply rp_ext
    intro Y
    have h := hr _ (place_difference i j Y)
    have hb (T S : Mat (D × L)) : rp R (T-S) = rp R T - rp R S := by
      simp [rp, mul_sub]
    rw [hb, map_sub, place_pair, place_pair, place_slack, place_slack] at h
    rw [rp_comm _ Y, rp_comm _ Y, rp_add, rp_add, rp_comm Y, rp_comm Y,
      rp_comm Y, rp_comm Y]
    linarith
  refine ⟨_, (ha i).add (hr' i), fun j => ?_, ?_⟩
  · rw [same j, add_sub_cancel_left]
    exact hr' j
  intro F hf
  have hn := (tester_iff hf.1).mp hf
  have hs : place i F ∈ slab L V := by
    intro P hp
    simp [place_block, apply_ite (rp _), hn P hp, hn 1 (proc_one V)]
  have h := hr _ hs
  rw [place_pair, place_slack, hn 1 (proc_one V), mul_one] at h
  rw [rp_comm, rp_add, rp_comm F, rp_comm F]
  linarith

end QuantumLearning.ProcessReading
end

end Papers.quantum_learning_and_measurement
