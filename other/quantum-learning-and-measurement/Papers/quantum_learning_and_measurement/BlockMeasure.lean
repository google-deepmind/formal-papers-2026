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

public import Papers.quantum_learning_and_measurement.BlockCountable
public import Papers.quantum_learning_and_measurement.BlockDiscretize

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The learner defines a probability measure

Countable additivity comes directly from the measurable laboratory.
Normalization follows by matching the single event consisting of the
whole output space with a complete finite survey.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

universe u v w

open MeasureTheory
namespace Last

variable {B P M : Type u} [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]
  [Fintype M] [DecidableEq M]
  {r k n : ℕ} {Ω : Type v} [MeasurableSpace Ω]
  {ρ : Mat (B × P) → Mat M} {p : Source B P → Set Ω → ℝ}

namespace Learner

theorem nonneg (h : Learner r n p) (X : Source B P) (s : Set Ω) : 0 ≤ p X s := by
  obtain ⟨_, _, _, _, hp, _, hd⟩ := h
  exact hd.nonneg X hp s

theorem mass_one [Nonempty B] (h : Learner r n p) (X : Source B P) :
    p X Set.univ = 1 := by
  obtain ⟨R, _, he⟩ := h.exact_report {Set.univ} (by simp)
  rw [← he X Set.univ (mem_singleton_self _), Report.sum_event]
  simpa using (R.run.distribution X.property).2

theorem empty (h : Learner r n p) (X : Source B P) : p X ∅ = 0 := by
  obtain ⟨_, _, _, _, _, _, hd⟩ := h
  exact hd.empty X

theorem sum_union (h : Learner r n p) (X : Source B P) {s : ℕ → Set Ω}
    (hs : ∀ j, MeasurableSet (s j)) (hd : Pairwise (fun i j => Disjoint (s i) (s j))) :
    ENNReal.ofReal (p X (⋃ j, s j)) = ∑' j, ENNReal.ofReal (p X (s j)) := by
  obtain ⟨_, _, _, _, hp, _, ht⟩ := h
  have hh := ht.countable X hp hs hd
  rw [← hh.tsum_eq]
  exact ENNReal.ofReal_tsum_of_nonneg (fun _ => ht.nonneg X hp _) hh.summable

/-- `law` has type `Measure Ω` in the learner defines a probability measure. -/
def law (h : Learner r n p) (X : Source B P) : Measure Ω :=
  Measure.ofMeasurable (fun s _ => ENNReal.ofReal (p X s))
    (by rw [h.empty, ENNReal.ofReal_zero]) fun _ hs hd => h.sum_union X hs hd

theorem law_real (h : Learner r n p) (X : Source B P) {s : Set Ω} (hs : MeasurableSet s) :
    (h.law X).real s = p X s := by
  rw [Measure.real_def, law, Measure.ofMeasurable_apply _ hs,
    ENNReal.toReal_ofReal (h.nonneg _ _)]

instance probability [Nonempty B] (h : Learner r n p) (X : Source B P) :
    IsProbabilityMeasure (h.law X) where
  measure_univ := by
    rw [law, Measure.ofMeasurable_apply _ MeasurableSet.univ, h.mass_one, ENNReal.ofReal_one]

end Learner
end Last


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
