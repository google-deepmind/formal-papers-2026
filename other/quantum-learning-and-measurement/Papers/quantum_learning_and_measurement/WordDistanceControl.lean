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

public import Papers.quantum_learning_and_measurement.WordDistanceIntegrate

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# From the information envelope to a strict distance bound
-/

noncomputable section
namespace QuantumLearning.WordDistance

open Set Filter Topology Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate


open Receiver.Decision
variable {A : Type} [Fintype A] {p : A → ℝ → ℝ} {e t r : ℝ}

theorem PathBound.distance (h : PathBound p r) :
    distSq (fun i => p i 0) (fun i => p i 1) ≤ 4800/49 * r := by
  have hp := h.total 0 ⟨le_rfl,zero_le_one⟩
  have hq := h.total 1 ⟨zero_le_one,le_rfl⟩
  let d := distSq (fun i => p i 0) (fun i => p i 1)
  have hr := h.pos
  have hd : 0 ≤ d := (dist_range hp hq).1
  have hh := h.chord (fun i => Real.sqrt (p i 1) - Real.sqrt (p i 0))
  simp only [← sq,root_sum hp hq] at hh
  change 2*d ≤ 8/7 * Real.sqrt (2*d*(150*r)) at hh
  have he := pow_le_pow_left₀ (show 0 ≤ 2*d by positivity) hh 2
  rw [mul_pow (8/7),Real.sq_sqrt (by positivity)] at he
  change d ≤ _
  rcases hd.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · apply le_of_mul_le_mul_left _ h0
    linarith only [he]

theorem PathBound.strict (h : PathBound p r) (hr : 0 < r) :
    distSq (fun i => p i 0) (fun i => p i 1) < 100*r := by
  linarith only [h.distance,hr]

end QuantumLearning.WordDistance


end

end Papers.quantum_learning_and_measurement
