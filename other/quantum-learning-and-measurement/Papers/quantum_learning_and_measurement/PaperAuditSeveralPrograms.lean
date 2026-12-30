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

public import Papers.quantum_learning_and_measurement.PaperAuditSeveralAxes

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Turning the chosen responses into a single classical lottery over fixed sequences
-/

noncomputable section
namespace QuantumLearning.Several.Fisher

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate


open StopBridge Reset.Precision CombFactor RepeatedReadout WordBinary WordDistance Reset.Ports

variable {p d : ℕ} {B : Procedures (Params p)} {F : Params p → ℝ}

theorem design_all (hn : ∀ v, 0 ≤ F v)
    (hs : ∀ v, ∃ u ∈ attainable B, √(F v) ≤ u v) (hd : 0 < d)
    {z : Fin d → (Params p →L[ℝ] ℝ)} (hz : ∀ i, z i ∈ shell F) :
    ∃ (A : Type) (_ : Fintype A) (L : A → Params p → ℝ),
      Randomized B d A L ∧ StopBridge.Law L ∧
      ∀ v, ∑ i, (z i v)^2 ≤ 8.99 * (d:ℝ) * StopFilter.information (observe v L) := by
  have h (i : Fin d) :
      ∃ (ι : Type) (_ : Fintype ι) (Q : ι → Params p → ℝ) (Z : ι → ℝ),
        Draw B ι Q ∧ StopBridge.Law Q ∧ Reports Q Z (coordinate (slopesOf z) i) 8.99 := by
    rw [along]
    apply finite_program hs (c := 9999/10000) (by norm_num) (by norm_num) (by norm_num)
    intro v
    linarith only [hz i v, hn v]
  choose α f Q Z he hl hw using h
  have hu (i : Fin d) : 0 ≤ uniform d i := by unfold uniform;positivity
  have hy := StopBridge.Law.mix hl hu (uniform_total hd)
  exact ⟨Σ i, α i,inferInstance,_,.choose hd he,hy,rich hy (selected_centered hd hw)
    (by positivity) (selected_bound hw)⟩

end QuantumLearning.Several.Fisher
end

end Papers.quantum_learning_and_measurement
