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

public import Papers.quantum_learning_and_measurement.ResetBridgeFiniteEarly
public import Papers.quantum_learning_and_measurement.ResetBridgeFiniteTaylor

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Enclosing the coherent branch before the stopping decision
-/

noncomputable section
namespace QuantumLearning.GatePair.Three.FiniteTest

open Set Filter Topology

/-- `leftUpper` is given by `(1-p)^2 * hiS2^2 + hiK2^2 * hiD * t * (2*(1-p) - loE*t)`. -/
def leftUpper (p t : ℝ) :=
  (1-p)^2 * hiS2^2 + hiK2^2 * hiD * t * (2*(1-p) - loE*t)

/-- `insideUpper` is given by `hiD * (1-t) * (2*p - loE*(1-t))`. -/
def insideUpper (p t : ℝ) :=
  hiD * (1-t) * (2*p - loE*(1-t))

variable {p t : ℝ}

theorem early_tight (h : Domain probe p t) : (entry p t h).earlySq ≤ leftUpper p t := by
  have ht := h.factor.1
  have he := mul_le_mul_of_nonneg_right deficit_second.1 ht
  have hx : 0 ≤ 2*(1-p)-deficit probe*t := by linarith only [h.stop,h.prior.2]
  have hm : 2*(1-p)-deficit probe*t ≤ 2*(1-p)-loE*t := by linarith only [he]
  have hk : 0 ≤ probe.ks 2 := (show 0 ≤ loK2 by norm_num [loK2]).trans cosine2_bounds.1
  have hd := div_nonneg (deficit_nonneg probe) (sq_nonneg probe.θ)
  have hD : 0 ≤ hiD := by norm_num [hiD]
  rw [Candidate.early_identity]
  exact add_le_add (mul_le_mul_of_nonneg_left sine_upper_bounds.2 (sq_nonneg (1-p)))
    (mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ hk cosine_upper.2 2) deficit_second.2 hd (sq_nonneg _)) ht)
        hm hx (mul_nonneg (mul_nonneg (sq_nonneg _) hD) ht))

theorem inside_tight (h : Domain probe p t) : (entry p t h).detSq ≤ insideUpper p t := by
  have ht := sub_nonneg.mpr h.factor.2
  have he := mul_le_mul_of_nonneg_right deficit_second.1 ht
  have hx : 0 ≤ 2*p-deficit probe*(1-t) := by linarith only [h.live,h.prior.1]
  have hm : 2*p-deficit probe*(1-t) ≤ 2*p-loE*(1-t) := by linarith only [he]
  have hd : 0 ≤ hiD := by norm_num [hiD]
  rw [Candidate.det_identity]
  exact mul_le_mul (mul_le_mul_of_nonneg_right deficit_second.2 ht) hm hx (mul_nonneg hd ht)

/-- `costLo` is given by `loD * (p+(1-t)*loK) + loS*r`. -/
def costLo (p t r : ℝ) := loD * (p+(1-t)*loK) + loS*r
/-- `costHi` is given by `hiD * (p+(1-t)*hiK) + hiS*r`. -/
def costHi (p t r : ℝ) := hiD * (p+(1-t)*hiK) + hiS*r

theorem cost_bounds (h : Domain probe p t) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hl : r ^ 2 ≤ insideLower p t) (hu : insideUpper p t ≤ s ^ 2) (hb : hiE * (1 - t) ≤ p) :
    costLo p t r ≤ (entry p t h).rawCost ∧ (entry p t h).rawCost ≤ costHi p t s := by
  have hp := h.prior.1
  have ht := sub_nonneg.mpr h.factor.2
  have hr' := Real.le_sqrt_of_sq_le (hl.trans (inside_bounds h hb).1)
  have hs' := Real.sqrt_le_iff.mpr ⟨hs,(inside_tight h).trans hu⟩
  have hk : 0 ≤ loK := by norm_num [loK]
  have hk' := hk.trans cosine_bounds.1
  have hK : 0 ≤ hiK := by norm_num [hiK]
  have hd := div_nonneg (deficit_nonneg probe) (sq_nonneg probe.θ)
  have hD : 0 ≤ hiD := by norm_num [hiD]
  have hs₀ : 0 ≤ loS := by norm_num [loS]
  have hs₁ : 0 ≤ hiS := by norm_num [hiS]
  rw [Candidate.raw_identity]
  exact ⟨add_le_add
      (mul_le_mul deficit_bounds.2.1 (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left cosine_bounds.1 ht)) (by positivity) hd)
      (mul_le_mul sine_ratio_bounds.1 hr' hr (hs₀.trans sine_ratio_bounds.1)),
    add_le_add (mul_le_mul deficit_second.2 (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left cosine_upper.1 ht)) (add_nonneg hp (mul_nonneg ht hk')) hD)
      (mul_le_mul sine_upper_bounds.1 hs' (Real.sqrt_nonneg _) hs₁)⟩

end QuantumLearning.GatePair.Three.FiniteTest


end

end Papers.quantum_learning_and_measurement
