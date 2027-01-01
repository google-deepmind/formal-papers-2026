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

public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Papers.quantum_learning_and_measurement.LearnBridgeBinaryCalibration

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Vanishing tests under history-dependent observations

The dominating measure and its mass may depend arbitrarily on the old record.
-/

open MeasureTheory Finset Filter ProbabilityTheory
open scoped Topology ENNReal
noncomputable section
namespace QuantumLearning.Calibration

universe u v w
variable {X : Type u} {H : Type v} {Y : Type w} [MeasurableSpace H] [MeasurableSpace Y]
  {μ : X → Measure H}

/-- `Dominated` is given by `∃ ν : Measure H, IsFiniteMeasure ν ∧ ∀ x, μ x ≤ ν`. -/
def Dominated (μ : X → Measure H) :=
  ∃ ν : Measure H, IsFiniteMeasure ν ∧ ∀ x, μ x ≤ ν

/-- `Vanishing` is given by `∀ z : ℕ → X, ∀ f : ℕ → H → ℝ≥0∞, (∀ n, Measurable (f n)) → (∀ n h, f
n h ≤ 1) → (∀ h, Tendsto (fun n => f n h) atTop (𝓝 0)) → Tendsto (fun n => ∫⁻ h, f n h ∂μ (z n))
atTop (𝓝 0)`. -/
def Vanishing (μ : X → Measure H) :=
  ∀ z : ℕ → X, ∀ f : ℕ → H → ℝ≥0∞,
  (∀ n, Measurable (f n)) → (∀ n h, f n h ≤ 1) →
  (∀ h, Tendsto (fun n => f n h) atTop (𝓝 0)) →
  Tendsto (fun n => ∫⁻ h, f n h ∂μ (z n)) atTop (𝓝 0)

theorem Dominated.vanishing (h : Dominated μ) : Vanishing μ := by
  obtain ⟨ν,hν,hle⟩ := h
  intro z f hf hb hl
  have hh := tendsto_lintegral_of_dominated_convergence
    (f := fun _ => 0) (μ := ν) (fun _ => 1) hf
    (fun n => Eventually.of_forall (hb n)) (by simp) (Eventually.of_forall hl)
  rw [lintegral_zero] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => zero_le) (fun n => lintegral_mono' (hle (z n)) le_rfl)

theorem Vanishing.next (h : Vanishing μ) (K : X → Kernel H Y) [∀ x, IsMarkovKernel (K x)]
    (hk : ∀ t, Vanishing (fun x => K x t)) :
    Vanishing (fun x => K x ∘ₘ μ x) := by
  intro z f hf hb hl
  let g : ℕ → H → ℝ≥0∞ := fun n t => ∫⁻ y, f n y ∂K (z n) t
  have hg (n) : Measurable (g n) := (hf n).lintegral_kernel
  have hg' (n t) : g n t ≤ 1 := (lintegral_mono (μ := K (z n) t)
    (f := f n) (g := fun _ => 1) (hb n)).trans_eq (by simp)
  have he (n) : (∫⁻ y, f n y ∂(K (z n) ∘ₘ μ (z n))) =
      ∫⁻ t, g n t ∂μ (z n) := by
    rw [Measure.comp_eq_comp_const_apply,Kernel.lintegral_comp _ _ _ (hf n)]
    rfl
  simp_rw [he]
  exact h z g hg hg' (fun t => hk t z f hf hb hl)


end QuantumLearning.Calibration
end

end Papers.quantum_learning_and_measurement
