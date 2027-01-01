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

public import Papers.quantum_learning_and_measurement.PaperAuditProcessSlab

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Homogeneous scores for positive tests
-/

noncomputable section
namespace QuantumLearning.ProcessReading

open _root_.Papers.quantum_learning_and_measurement.Phase Matrix Set Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate


variable {D L : Type} [Fintype D] [DecidableEq D] [Fintype L]
    {V : Submodule ℝ (Mat D)}

omit [DecidableEq D] in
lemma pair_sum (P : Mat D) (F : L → Mat D) :
    rp P (∑ i, F i) = ∑ i, rp P (F i) := by
  simp [rp, Matrix.mul_sum, Matrix.trace_sum]

lemma slab_one [DecidableEq L] (hv : traceless V) : (1 : Mat (D × L)) ∈ slab L V := by
  intro P hp
  simp only [blockDiag_one, Pi.one_apply, rp_one, proc.trace_re hv hp,
    proc.trace_re hv (proc_one V)]

/-- A bound on ordinary tests automatically extends to homogeneous tests. -/
lemma homogeneous {A F : L → Mat D} {c : ℝ} (hc : c ∈ upperBounds (values V A))
    (hp : ∀ i, (F i).PosSemidef)
    (hn : ∀ P, proc V P → (∑ i, rp P (F i)) = ∑ i, rp 1 (F i)) :
    score A F ≤ c * ∑ i, rp 1 (F i) := by
  let d := ∑ i, rp 1 (F i)
  have hp' : ∀ i, 0 ≤ rp 1 (F i) := fun i =>
    rp_nonneg PosSemidef.one (hp i)
  have hd : 0 ≤ d := sum_nonneg fun i _ => hp' i
  rcases hd.eq_or_lt with hd0 | hd0
  · have hz : ∀ i, F i = 0 := by
      intro i
      apply trace_re_zero (hp i)
      rw [← rp_one, rp_comm]
      exact le_antisymm ((single_le_sum (f := fun i => rp 1 (F i))
        (fun j _ => hp' j) (mem_univ i)).trans_eq hd0.symm) (hp' i)
    simp [score, hz]
  have hp'' : ∀ i, (d⁻¹ • F i).PosSemidef :=
    fun i => (hp i).smul (inv_pos.mpr hd0).le
  have ht : test V (fun i => d⁻¹ • F i) := by
    refine ⟨hp'', (tester_iff (posSemidef_sum _ (fun i _ => hp'' i))).mpr ?_⟩
    intro P hP
    rw [pair_sum]
    simp only [rp_smul, ← mul_sum, hn P hP]
    exact inv_mul_cancel₀ hd0.ne'
  have h := hc (show score A (fun i => d⁻¹ • F i) ∈ values V A from ⟨_,ht,rfl⟩)
  simp only [score, rp_smul, ← mul_sum] at h
  exact (inv_mul_le_iff₀ hd0).mp h |>.trans_eq (mul_comm _ _)

end QuantumLearning.ProcessReading
end

end Papers.quantum_learning_and_measurement
