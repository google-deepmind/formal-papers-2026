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

public import Papers.quantum_learning_and_measurement.StopBridgePolicies

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}
variable {B : Multiset ℕ} {a b : ℕ} {t : Tree} {q : ℕ → ℝ}

/-- `samplingFilter` has type `Policy (Multiset ℕ)` in the companion construction. -/
def samplingFilter : Policy (Multiset ℕ) where
  rule B _ := draw B
  next B i := B.erase i

namespace Stock

lemma sampling_valid (h : Stock B t) : samplingFilter.valid t B := by
  induction t generalizing B with
  | endRun => exact True.intro
  | node d c ih =>
    rw [Policy.valid]
    have hq := draw_law h.nonempty
    rw [← h.choices] at hq
    exact ⟨hq,fun i hi => ih i (h.child hi)⟩

lemma sampling_value (h : Stock B t) (hc : Cap B L) :
    samplingFilter.value t B = Tree.sampling L t B := by
  induction t generalizing B with
  | endRun => exact rfl
  | node d c ih =>
    rw [Policy.value,Tree.sampling,drawStep_eq,← h.choices,
      reward_extend (fun _ hi => d.le_last hi) (draw B) (h.limit hc)]
    apply congrArg (_ + ·)
    exact sum_congr rfl fun i hi => congrArg (draw B i * ·) (ih i (h.child hi) (hc.erase i))

theorem filter_attains (h : Stock B t) (hc : Cap B L) :
    ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → ℝ → ℝ),
      samplingFilter.Runs t B P ∧ QubitTree t.layout P ∧ Physical t.layout P ∧
      StopFilter.information (observe 1 P) = Tree.sampling L t B ∧
      totalRoot L B - L ≤ √(StopFilter.information (observe 1 P)) ∧
      2/3 * totalRoot L B ^ 2 ≤ StopFilter.information (observe 1 P) := by
  obtain ⟨Ω,f,P,hp⟩ := Policy.realizes h.sampling_valid
  refine ⟨Ω,f,P,hp,hp.qubit,hp.qubit.physical,?_⟩
  rw [hp.information,h.sampling_value hc]
  exact ⟨rfl,h.sampling_root L,h.sampling_fraction L⟩

end Stock
end QuantumLearning.StopBridge.Prices
end

end Papers.quantum_learning_and_measurement
