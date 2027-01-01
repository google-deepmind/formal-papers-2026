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

public import Papers.quantum_learning_and_measurement.LearnBridgeDirectAtom
public import Papers.quantum_learning_and_measurement.LearnBridgeDirectEntropy

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An interior variance and the two normal laws at distance K ε on either side
-/

open MeasureTheory Filter Finset ProbabilityTheory InformationTheory
open scoped Topology ENNReal ComplexConjugate NNReal Real
noncomputable section
namespace QuantumLearning.Stationary.Info.Direct

open Lines Bands Spectrum Wick
open Wick.Readout

variable {ι : Type} [Fintype ι] {M s g G a b : ℝ}

variable {b₀ K ε : ℝ}

open scoped Classical in
/-- Fields of `DCWindow` for an interior variance and the two normal laws at distance K ε on
either side: `center`, `scale`, `accuracy`, `lower`, `upper`. -/
structure DCWindow (M b₀ K ε : ℝ) : Prop where
  /-- `DCWindow.center` has type `0 < b₀`. -/
  center : 0 < b₀
  /-- `DCWindow.scale` has type `0 < K`. -/
  scale : 0 < K
  /-- `DCWindow.accuracy` has type `0 < ε`. -/
  accuracy : 0 < ε
  /-- `DCWindow.lower` has type `b₀/2 ≤ b₀ - K*ε`. -/
  lower : b₀/2 ≤ b₀ - K*ε
  /-- `DCWindow.upper` has type `b₀ + K*ε ≤ M`. -/
  upper : b₀ + K*ε ≤ M

open scoped Classical in
theorem dc_window (hb : 0 < b₀) (hm : b₀ < M) (hK : 0 < K) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), DCWindow M b₀ K ε := by
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds
      (eventually_le_nhds (div_pos (half_pos hb) hK)),
    eventually_nhdsWithin_of_eventually_nhds
      (eventually_le_nhds (div_pos (sub_pos.mpr hm) hK))] with ε he hv hw
  exact ⟨hb,hK,he,by linarith [(le_div_iff₀ hK).mp hv],by linarith [(le_div_iff₀ hK).mp hw]⟩

open scoped Classical in
/-- `dcCost` is given by `8*K^2 / b₀^2`. -/
def dcCost (b₀ K : ℝ) := 8*K^2 / b₀^2

open scoped Classical in
theorem dcCost_pos (hb : 0 < b₀) (hK : 0 < K) : 0 < dcCost b₀ K := by
  unfold dcCost
  positivity

namespace DCWindow
variable (h : DCWindow M b₀ K ε)
include h

open scoped Classical in
theorem ordered : b₀ - K*ε < b₀ + K*ε := by linarith [mul_pos h.scale h.accuracy]

open scoped Classical in
theorem low_pos : 0 < b₀ - K*ε := (half_pos h.center).trans_le h.lower

open scoped Classical in
theorem high_pos : 0 < b₀ + K*ε := h.low_pos.trans h.ordered

open scoped Classical in
/-- `low` is given by `⟨b₀ - K*ε,h.low_pos.le⟩`. -/
def low : ℝ≥0 := ⟨b₀ - K*ε,h.low_pos.le⟩
open scoped Classical in
/-- `high` is given by `⟨b₀ + K*ε,h.high_pos.le⟩`. -/
def high : ℝ≥0 := ⟨b₀ + K*ε,h.high_pos.le⟩

open scoped Classical in
theorem values : (h.low:ℝ) = b₀ - K*ε ∧ (h.high:ℝ) = b₀ + K*ε := ⟨rfl,rfl⟩

open scoped Classical in
theorem low_ne : h.low ≠ 0 := NNReal.coe_ne_zero.mp h.low_pos.ne'

open scoped Classical in
theorem high_ne : h.high ≠ 0 := NNReal.coe_ne_zero.mp h.high_pos.ne'

open scoped Classical in
theorem low_allowed (hs : 0 < s) : admissible M s (0,b₀ - K*ε) :=
  dc_admissible hs h.low_pos.le (h.ordered.le.trans h.upper)

open scoped Classical in
theorem high_allowed (hs : 0 < s) : admissible M s (0,b₀ + K*ε) :=
  dc_admissible hs h.high_pos.le h.upper

open scoped Classical in
theorem charge_le : charge h.low h.high ≤ dcCost b₀ K * ε^2 := by
  refine (dc_charge_ceiling (v := h.low) (w := h.high) h.center h.lower
    (h.lower.trans h.ordered.le)).trans_eq ?_
  rw [h.values.1,h.values.2,dcCost]
  ring

open scoped Classical in
theorem kl :
    ENNReal.ofReal (K^2/(2*M^2)*ε^2) ≤ klDiv (field h.low) (field h.high) ∧
    klDiv (field h.low) (field h.high) ≤ ENNReal.ofReal (dcCost b₀ K * ε^2) := by
  refine ⟨?_,(field_price h.low_ne h.high_ne).trans (ENNReal.ofReal_le_ofReal h.charge_le)⟩
  refine le_trans (le_of_eq ?_) (dc_kl_floor h.low_ne h.high_ne (h.ordered.le.trans h.upper)
      h.upper)
  rw [h.values.1,h.values.2]
  congr 1
  ring


end DCWindow
end QuantumLearning.Stationary.Info.Direct
end

end Papers.quantum_learning_and_measurement
