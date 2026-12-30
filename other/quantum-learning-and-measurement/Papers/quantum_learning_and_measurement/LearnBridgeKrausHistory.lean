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

public import Papers.quantum_learning_and_measurement.LearnBridgeCalibrationClass
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Trace-density bounds for observation trajectories

Columns index the accessible input. Rows index the output and hidden Kraus
label together. Between observations the coordinates can be regrouped
and evolved by any isometry of the enlarged joint state.
-/

open MeasureTheory Finset Filter ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Calibration.Kraus

universe u v w
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] {b l k r : ℕ}

/-- `mass` is given by `∑ i, ‖v i‖^2`. -/
def mass (v : Fin k → E) := ∑ i, ‖v i‖^2

/-- `trace` is given by `∑ j, ∑ i, ‖A j i‖^2`. -/
def trace (A : Fin r → Fin b → ℂ) := ∑ j, ∑ i, ‖A j i‖^2

/-- `applyStack` is given by `∑ i, A j i • v i`. -/
def applyStack (A : Fin r → Fin b → ℂ) (v : Fin b → E) (j : Fin r) :=
  ∑ i, A j i • v i

omit [NormedSpace ℂ E] in
theorem mass_nonneg (v : Fin k → E) : 0 ≤ mass v :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem stack_bound (A : Fin r → Fin b → ℂ) (v : Fin b → E) :
    mass (applyStack A v) ≤ trace A * mass v := by
  rw [trace,Finset.sum_mul]
  refine sum_le_sum fun j _ => ?_
  have h := norm_sum_le univ (fun i => A j i • v i)
  simp_rw [norm_smul] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (sum_mul_sq_le_sq_mul_sq univ (fun i => ‖A j i‖) (fun i => ‖v i‖))

/-- Path in trace-density bounds for observation trajectories. -/
inductive Path (b : ℕ) : ℕ → {E : Type u} → [NormedAddCommGroup E] →
    [NormedSpace ℂ E] → {k : ℕ} → (Fin k → E) → Prop
  | start {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] {k : ℕ}
      (v : Fin k → E) (hv : mass v = 1) : Path b 0 v
  | next {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
      [NormedAddCommGroup F] [NormedSpace ℂ F] {k l r : ℕ} {v : Fin k → E}
      (h : Path b l v) (U : (Fin k → E) → Fin b → F)
      (hu : ∀ w, mass (U w) ≤ mass w) (A : Fin r → Fin b → ℂ)
      (ht : trace A ≤ b) : Path b (l+1) (applyStack A (U v))

theorem Path.bound {v : Fin k → E} (h : Path b l v) : mass v ≤ (b:ℝ)^l := by
  induction h with
  | start v hv => simp [hv]
  | next h U hu A ht ih =>
    rw [pow_succ']
    exact (stack_bound A _).trans
      (mul_le_mul ht ((hu _).trans ih) (mass_nonneg _) (by positivity))

/-- `Weight` is given by `∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E) (k : ℕ)
(v : Fin k → E), Path b l v ∧ p = ENNReal.ofReal (mass v)`. -/
def Weight (b l : ℕ) (p : ℝ≥0∞) :=
  ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E) (k : ℕ)
    (v : Fin k → E), Path b l v ∧ p = ENNReal.ofReal (mass v)

theorem Weight.bound {p : ℝ≥0∞} (h : Weight.{u} b l p) :
    p ≤ ENNReal.ofReal ((b:ℝ)^l) := by
  obtain ⟨E,i,j,k,v,hv,rfl⟩ := h
  exact ENNReal.ofReal_le_ofReal hv.bound


end QuantumLearning.Calibration.Kraus
end

end Papers.quantum_learning_and_measurement
