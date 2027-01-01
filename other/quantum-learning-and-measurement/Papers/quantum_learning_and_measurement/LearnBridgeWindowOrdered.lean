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

public import Papers.quantum_learning_and_measurement.LearnBridgeWindowTest

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Ordered Fourier inequality for bounded measurable functions
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dual
namespace Window

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {p : ℕ} {a b M d u : ℝ} {F U : ℝ → ℂ} {f g : ℝ → E}
    {q r : ℤ → ℂ} {s : Finset ℤ}

theorem split_estimate (h : Bounded F) (hf : Test time f 1) (hg : Test time g 1)
    (hq : Price p d (samples F)) (hd : 0 ≤ d) (hp : 2 ≤ p) (ha : 0 < a) :
    ‖∫ z in triangle 0 1, pairing F f g z‖ ≤ 2*a + constant p * (d+a) := by
  obtain ⟨s,hs⟩ := ((residual_tends h).eventually
    (gt_mem_nhds (show 0 < a^2 by positivity))).exists
  have hi := pairing_int h hf hg
  have hj := pairing_int (poly_bounded (frequency F) s) hf hg
  have hr := pairing_small (h.residual s) hf hg ha hs.le
  have he : pairing (residual F s) f g = pairing F f g - pairing (poly (frequency F) s) f g := by
    funext z
    simp only [pairing,residual,Pi.sub_apply,sub_mul]
  simp only [he,Pi.sub_apply,integral_sub hi hj] at hr
  have hh := ordered (synthesis _ s) (by omega) (add_nonneg hd ha.le)
    (poly_price h hq hd hp ha hs.le) hf hg
  exact (norm_le_norm_sub_add _ _).trans (add_le_add hr hh)

theorem ordered_measurable (h : Bounded F) (hf : Test time f 1) (hg : Test time g 1)
    (hq : Price p d (samples F)) (hd : 0 ≤ d) (hp : 2 ≤ p) :
    ‖∫ z in triangle 0 1, pairing F f g z‖ ≤ constant p * d := by
  have hlim : Tendsto (fun a : ℝ => 2*a + constant p * (d+a))
      (𝓝[>] 0) (𝓝 (constant p*d)) := by
    simpa [ContinuousWithinAt] using (show Continuous fun a : ℝ => 2*a + constant p * (d+a) by
      fun_prop).continuousWithinAt (s := Set.Ioi 0) (x := 0)
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact split_estimate h hf hg hq hd hp ha

/-- `modes` is given by `∫ t in lags, tone i t * damped F t`. -/
def modes (F : ℝ → ℂ) (i : ℤ) := ∫ t in lags, tone i t * damped F t

theorem unnormalized (h : Bounded F) (hf : Test time f 1) (hg : Test time g 1)
    (hq : Price p d (modes F)) (hd : 0 ≤ d) (hp : 2 ≤ p) :
    ‖∫ z in triangle 0 1, F (z.1-z.2) * inner ℂ (f z.1) (g z.2)‖ ≤ constant p * d := by
  refine ordered_measurable h hf hg (fun s => (sum_le_sum fun i _ => ?_).trans (hq s)) hd hp
  rw [sample_eq,norm_smul]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)) _


end Window
end Dual
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
