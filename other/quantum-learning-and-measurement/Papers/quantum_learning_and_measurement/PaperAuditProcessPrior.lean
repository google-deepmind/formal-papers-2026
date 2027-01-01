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

public import Papers.quantum_learning_and_measurement.PaperAuditProcessSheet

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Finite fixed-prior ensembles as a special case of a process source
-/

noncomputable section
namespace QuantumLearning.ProcessReading

open _root_.Papers.quantum_learning_and_measurement.Phase Matrix Set Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate


variable {D L : Type} [Fintype D] [DecidableEq D] [Fintype L]
    {V : Submodule ℝ (Mat D)}

variable {π : L → ℝ} {X : L → Mat D} {n : ℕ}

/-- This important special case has a label selected independently of the tester. -/
def weighted (π : L → ℝ) (X : L → Mat D) := fun j => π j • X j

omit [Fintype D] in
theorem ensemble (hπ : ∀ j, 0 ≤ π j) (hs : ∑ j, π j = 1)
    (hx : ∀ j, proc V (X j)) : source V (weighted π X) := by
  have hp (j) : (weighted π X j).PosSemidef := (hx j).1.smul (hπ j)
  refine ⟨hp,posSemidef_sum _ (fun j _ => hp j),?_⟩
  have h : ∑ j, π j • (X j - 1) ∈ V :=
    V.sum_mem (fun j _ => V.smul_mem _ (hx j).2)
  simpa only [smul_sub, sum_sub_distrib, ← sum_smul, hs, one_smul, weighted] using h

omit [Fintype D] [DecidableEq D] [Fintype L] in
theorem iid (π : L → ℝ) (X : L → Mat D) (k : Fin n → L) :
    copies (weighted π X) k = (∏ i, π (k i)) • copies X k :=
  Stream.tensor_smul (fun i => π (k i)) (fun i => X (k i))

/-- The marginal prior is the same for every joint experiment. -/
theorem input_law (π : L → ℝ) (hx : ∀ j, proc V (X j))
    {H : Sheet D L n} (hH : valid V H) (k : Fin n → L) :
    (∑ g, rp (H g) (copies (weighted π X) k)) = ∏ i, π (k i) := by
  classical
  rw [iid]
  simp only [rp_smul, ← mul_sum, copies]
  rw [hH.2 _ (fun i => hx (k i)), mul_one]

end QuantumLearning.ProcessReading
end

end Papers.quantum_learning_and_measurement
