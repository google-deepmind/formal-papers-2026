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

public import Papers.quantum_learning_and_measurement.ResetBridgeFiniteAngle

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Bounds on the two squared overlaps before the final rotation
-/

noncomputable section
namespace QuantumLearning.GatePair.Three.FiniteTest

open Set Filter Topology

/-- `entry` has type `Candidate` in bounds on the two squared overlaps before the final rotation.
-/
def entry (p t : ℝ) (h : Domain probe p t) : Candidate :=
  ⟨probe,by norm_num [probe],p,t,h⟩

/-- `leftLower` is given by `(1-p)^2 * loS2^2 + loK2^2 * loD * t * (2*(1-p) - hiE*t)`. -/
def leftLower (p t : ℝ) :=
  (1-p)^2 * loS2^2 + loK2^2 * loD * t * (2*(1-p) - hiE*t)

/-- `insideLower` is given by `loD * (1-t) * (2*p - hiE*(1-t))`. -/
def insideLower (p t : ℝ) :=
  loD * (1-t) * (2*p - hiE*(1-t))

variable {p t : ℝ}

lemma feasible (hp : p ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (ha : hiE * t ≤ 1 - p) (hb : hiE * (1 - t) ≤ p) : Domain probe p t :=
  ⟨hp,ht,(mul_le_mul_of_nonneg_right deficit_bounds.1 ht.1).trans ha,
    (mul_le_mul_of_nonneg_right deficit_bounds.1 (sub_nonneg.mpr ht.2)).trans hb⟩

theorem early_bounds (h : Domain probe p t) (ha : hiE * t ≤ 1 - p) :
    leftLower p t ≤ (entry p t h).earlySq ∧ (entry p t h).earlySq ≤ 4*(1-p)^2+(1-p)*t := by
  let k := probe.ks 2
  let d := deficit probe / probe.θ^2
  have hk : loK2 ≤ k := cosine2_bounds.1
  have hk' : k ≤ 1 := cosine2_bounds.2
  have hd : loD ≤ d := deficit_bounds.2.1
  have hd' : d ≤ 1/2 := deficit_bounds.2.2
  have hK : 0 ≤ loK2 := by norm_num [loK2]
  have hD : 0 ≤ loD := by norm_num [loD]
  have ht := h.factor.1
  have hA := sub_nonneg.mpr h.prior.2
  have he := mul_le_mul_of_nonneg_right deficit_bounds.1 ht
  have h0 := mul_nonneg (deficit_nonneg probe) ht
  have hx : 0 ≤ 2*(1-p)-hiE*t := by linarith only [ha,hA]
  have hm : 2*(1-p)-hiE*t ≤ 2*(1-p)-deficit probe*t := by linarith only [he]
  have hm' : 2*(1-p)-deficit probe*t ≤ 2*(1-p) := sub_le_self _ h0
  rw [Candidate.early_identity]
  change leftLower p t ≤ (1-p)^2*((1-k^2)/probe.θ^2)+k^2*d*t*(2*(1-p)-deficit probe*t) ∧
    (1-p)^2*((1-k^2)/probe.θ^2)+k^2*d*t*(2*(1-p)-deficit probe*t) ≤ _
  constructor
  · unfold leftLower
    exact add_le_add (mul_le_mul_of_nonneg_left double_sine_bounds.1 (sq_nonneg _))
      (mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul (pow_le_pow_left₀ hK hk 2) hd hD (sq_nonneg _)) ht) hm hx
        (mul_nonneg (mul_nonneg (sq_nonneg _) (hD.trans hd)) ht))
  · have bb := mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul (pow_le_pow_left₀ (hK.trans hk) hk' 2) hd' (hD.trans hd) (sq_nonneg _)) ht)
        hm' (hx.trans hm) (by positivity)
    exact (add_le_add (mul_le_mul_of_nonneg_left double_sine_bounds.2 (sq_nonneg (1-p)))
        bb).trans_eq
      (by ring)

theorem inside_bounds (h : Domain probe p t) (hb : hiE * (1 - t) ≤ p) :
    insideLower p t ≤ (entry p t h).detSq ∧ (entry p t h).detSq ≤ p*(1-t) := by
  have hp := h.prior.1
  have ht := sub_nonneg.mpr h.factor.2
  have he := mul_le_mul_of_nonneg_right deficit_bounds.1 ht
  have h0 := mul_nonneg (deficit_nonneg probe) ht
  have hs : 0 ≤ 2*p-hiE*(1-t) := by linarith only [hp,hb]
  have hd : 0 ≤ loD := by norm_num [loD]
  have hm : 2*p-hiE*(1-t) ≤ 2*p-deficit probe*(1-t) := by linarith only [he]
  rw [Candidate.det_identity]
  constructor
  · exact mul_le_mul (mul_le_mul_of_nonneg_right deficit_bounds.2.1 ht) hm hs
      (mul_nonneg (hd.trans deficit_bounds.2.1) ht)
  · exact (mul_le_mul (mul_le_mul_of_nonneg_right deficit_bounds.2.2 ht)
      (sub_le_self (2*p) h0) (hs.trans hm) (by positivity)).trans_eq (by ring)

end QuantumLearning.GatePair.Three.FiniteTest


end

end Papers.quantum_learning_and_measurement
