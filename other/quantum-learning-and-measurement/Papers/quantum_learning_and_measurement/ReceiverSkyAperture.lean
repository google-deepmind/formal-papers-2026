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

public import Papers.quantum_learning_and_measurement.ReceiverSkyS2Odds
public import Papers.quantum_learning_and_measurement.ReceiverSkyVirgoMass

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Diameter, inertia and a perfect decision under ideal coherent control
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Receiver

/-- Diameter in micrometres. Keep the density and the separation as a
fraction of the diameter fixed. The two preparations use opposite moments. -/
def moment (d : ℝ) :=
  density * (4/3) * π * ((d / 10^6)/2)^3 / 2 * (d / 10^6)^2

/-- `gain` is given by `(d/1.5)^5`. -/
def gain (d : ℝ) := (d/1.5)^5

theorem fifth_power (d : ℝ) : moment d = gain d * inertia := by
  rw [moment,gain,inertia,mass,Decision.diameter]
  ring

theorem gain_increases {d D : ℝ} (h : 0 ≤ d) (hl : d ≤ D) :
    gain d ≤ gain D := by
  apply pow_le_pow_left₀ (div_nonneg h (by norm_num))
  exact div_le_div_of_nonneg_right hl (by norm_num) |>.trans_eq rfl

variable {ι : Type} [Fintype ι]

/-- Uniform, error-free classification of the two specified histories.
The operator for each pulse must be an allowed quadrupole. -/
def errorFree (d : ℝ) (e : Tape ι) (N : Submodule ℝ (Tape ι)) : Prop :=
  ∃ (u : ι → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) (M : Readout Bool),
    ∀ x ∈ N, (tideReading hu M).law x false = 1 ∧
      (tideReading hu M).law (x + gain d • e) true = 1

theorem sharp_size (d : ℝ) (hd : 0 ≤ d) (e : Tape ι) (N : Submodule ℝ (Tape ι)) :
    errorFree d e N ↔ π/2 ≤ gain d * Metric.infDist e (N : Set _) := by
  have hg : 0 ≤ gain d := by unfold gain; positivity
  rw [← perfect_gain e N hg]
  constructor
  · rintro ⟨u,hu,M,h⟩
    apply (probability _ _ _).mp
    refine ⟨u,hu,M,fun x hx => ?_⟩
    rw [averageSuccess,(h x hx).1,(h x hx).2]
    norm_num
  · intro h
    obtain ⟨u,hu,M,hm⟩ := tidal_success (gain d • e) N
    refine ⟨u,hu,M,fun x hx => ?_⟩
    obtain ⟨a,b⟩ := hm x hx
    have hh := Real.sin_le_one (separation (gain d • e) N)
    unfold odds at h
    exact ⟨by linarith only [a,hh,h],by linarith only [b,hh,h]⟩

/-- A pair of thresholds applies to all smaller or larger preparations,
including the degenerate zero-diameter case. -/
def thresholdBand (e : Tape ι) (N : Submodule ℝ (Tape ι)) (a b : ℝ) :=
  (∀ d, 0 ≤ d → d ≤ a → ¬ errorFree d e N) ∧
  (∀ d, b ≤ d → errorFree d e N)

theorem valid_band {e : Tape ι} {N : Submodule ℝ (Tape ι)} {a b : ℝ} (hb : 0 ≤ b)
    (hu : gain a * Metric.infDist e (N : Set _) < π / 2)
    (hl : π / 2 ≤ gain b * Metric.infDist e (N : Set _)) :
    thresholdBand e N a b := by
  constructor
  · intro d hd hu'
    rw [sharp_size d hd]
    exact (lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (gain_increases hd hu') Metric.infDist_nonneg) hu).not_ge
  · intro d hd
    rw [sharp_size d (hb.trans hd)]
    exact hl.trans (mul_le_mul_of_nonneg_right (gain_increases hb hd) Metric.infDist_nonneg)

theorem no_size_for_static (C : ℂ) {d : ℝ} (hd : 0 ≤ d) :
    ¬ errorFree d (skyAction C) constantSky := by
  rw [sharp_size d hd,Metric.infDist_zero_of_mem (sky_member C),mul_zero]
  exact (half_pos Real.pi_pos).not_ge

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
