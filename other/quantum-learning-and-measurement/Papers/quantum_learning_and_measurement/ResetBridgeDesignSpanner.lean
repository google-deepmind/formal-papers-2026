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

public import Papers.quantum_learning_and_measurement.ResetBridgeDesignBasis

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset
open scoped Matrix

noncomputable section
namespace QuantumLearning.Reset.Reuse.Design

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
variable {B : Matrix ι ι ℝ} {x y H : ι → ℝ} {v : κ → ι → ℝ}

theorem continuous_det :
    Continuous (fun v : κ → ι → ℝ => (information v).det) := by
  apply Continuous.matrix_det
  apply continuous_finsetSum
  intro i _
  apply continuous_matrix
  intro j k
  simp only [vecMulVec_apply]
  fun_prop

omit [DecidableEq ι] in
theorem spanner [Nonempty ι] {S : Set (ι → ℝ)}
    (hc : IsCompact S) (hS : Separating S)
    (hr : Fintype.card κ = 2 * Fintype.card ι - 1) :
    ∃ v : κ → ι → ℝ, (∀ i, v i ∈ S) ∧
      ∀ y ∈ S, ∀ H, (y ⬝ᵥ H) ^ 2 ≤ ∑ i, (v i ⬝ᵥ H) ^ 2 := by
  classical
  classical
  have hp : 0 < Fintype.card ι := Fintype.card_pos
  obtain ⟨u, hu, hpos⟩ := seed hS (show Fintype.card ι ≤ Fintype.card κ by omega)
  have hs := isCompact_univ_pi (fun _ : κ => hc)
  have hh : u ∈ Set.univ.pi (fun _ : κ => S) := fun i _ => hu i
  obtain ⟨v, hv, hm⟩ := hs.exists_isMaxOn ⟨u, hh⟩ continuous_det.continuousOn
  have h : 0 < (information v).det := hpos.trans_le (hm hh)
  refine ⟨v, fun i => hv i (Set.mem_univ _), fun y hy => transfer h ?_⟩
  apply leverage_le_one h hr
  intro i
  rw [← replace]
  apply hm
  intro j _
  by_cases hj : j = i
  · subst j
    simpa
  rw [Function.update_of_ne hj]
  exact hv j (Set.mem_univ _)

end QuantumLearning.Reset.Reuse.Design

end

end Papers.quantum_learning_and_measurement
