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

public import Papers.quantum_learning_and_measurement.PaperAuditSeveralRegister

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A true memory cost against one attainable record, with no choice of sensor
-/

noncomputable section
namespace QuantumLearning.Several.Fisher

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate


open StopBridge Reset.Precision CombFactor RepeatedReadout WordBinary WordDistance Reset.Ports

open _root_.Papers.quantum_learning_and_measurement.Phase.VectorMemory Filter Topology

variable {p d : ℕ}

theorem limit_share (hp : 0 < p) (d : ℕ) :
    Tendsto (fraction p d) atTop (𝓝 ((min p (d-1) : ℕ) / (p:ℝ))) :=
  limit_fraction hp (min_le_left _ _)

theorem qubit_limit (hp : 0 < p) :
    Tendsto (fraction p 2) atTop (𝓝 (1/(p:ℝ))) := by
  simpa only [show min p (2-1) = 1 by omega, Nat.cast_one] using limit_share hp 2

/-- The same full-memory experiment beats every qubit experiment
in some direction. Which direction may depend on the qubit experiment. -/
theorem joint_obstruction (hp : 0 < p) {c : ℝ} (hc : 1 / (p : ℝ) < c) :
    ∀ᶠ m in atTop, ∃ (A : Type) (_ : Fintype A) (P : A → Params p → ℝ),
      Achieved p (p+1) m P ∧ infoMatrix P = (4 * (m:ℝ)^2) • 1 ∧
      ∀ (B : Type) [Fintype B] (Q : B → Params p → ℝ),
        Achieved p 2 m Q → ¬ c • infoMatrix P ≤ infoMatrix Q := by
  filter_upwards [eventually_gt_atTop 0, (qubit_limit hp).eventually (gt_mem_nhds hc)]
    with m hm hu
  obtain ⟨A,_,P,ha,he,hr⟩ := exact_loss hp (d := 2) (by decide) hm
  refine ⟨A,_,P,ha,he,?_⟩
  intro B _ Q hq hh
  exact hu.not_ge (hr.2 ⟨B,_,Q,hq,hh⟩)

end QuantumLearning.Several.Fisher
end

end Papers.quantum_learning_and_measurement
