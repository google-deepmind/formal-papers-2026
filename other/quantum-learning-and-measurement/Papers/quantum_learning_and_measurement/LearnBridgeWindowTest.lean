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

public import Papers.quantum_learning_and_measurement.LearnBridgeWindowLag

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Polynomial approximation of the ordered integral and its price at the same time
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

omit [CompleteSpace E] in
theorem pairing_le (hf : Test time f 1) (hg : Test time g 1)
    {z : ℝ × ℝ} (hz : z ∈ triangle 0 1) :
    ‖pairing F f g z‖ ≤ ‖F (z.1-z.2)‖ := by
  rw [pairing,norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ((norm_inner_le_norm _ _).trans ?_)
  exact (mul_le_of_le_one_left (norm_nonneg _) (hf.limited _ hz.1.1)).trans (hg.limited _ hz.1.2)

omit [CompleteSpace E] in
theorem pairing_int (h : Bounded F) (hf : Test time f 1) (hg : Test time g 1) :
    IntegrableOn (pairing F f g) (triangle 0 1) := by
  have hm := (h.measurable.comp (measurable_fst.sub measurable_snd)).stronglyMeasurable.mul
    ((hf.strong.comp_measurable measurable_fst).inner (hg.strong.comp_measurable measurable_snd))
  exact ((lag_int h).mono_set (triangle_sub le_rfl le_rfl)).mono'
    hm.aestronglyMeasurable ((ae_restrict_mem (triangle_measurable _ _)).mono fun _ hz =>
      pairing_le hf hg hz)

omit [CompleteSpace E] in
theorem pairing_small (h : Bounded F) (hf : Test time f 1) (hg : Test time g 1)
    (ha : 0 < a) (he : energy F ≤ a ^ 2) :
    ‖∫ z in triangle 0 1, pairing F f g z‖ ≤ 2*a := by
  have hs := triangle_sub (le_refl 0) (le_refl 1)
  refine (norm_integral_le_of_norm_le ((lag_int h).mono_set hs)
    ((ae_restrict_mem (triangle_measurable _ _)).mono fun _ hz => pairing_le hf hg hz)).trans ?_
  exact (setIntegral_mono_set (s := triangle 0 1) (lag_int h) (Eventually.of_forall fun _ =>
      norm_nonneg _)
    (Eventually.of_forall fun _ hz => hs hz)).trans (lag_small h ha he)

theorem samples_sub (h : Bounded F) (k : Bounded U) :
    samples (F-U) = samples F - samples U := by
  have he : damped (F-U) = damped F - damped U := by
    funext t
    simp [damped,smul_sub]
  funext i
  rw [samples,he,frequency_sub h.damped k.damped]
  rfl

theorem poly_price (h : Bounded F) (hq : Price p d (samples F))
    (hd : 0 ≤ d) (hp : 2 ≤ p) (ha : 0 < a) (he : energy (residual F s) ≤ a ^ 2) :
    Price p (d+a) (samples (poly (frequency F) s)) := by
  have hb := price_energy (h.residual s) hp ha.le he
  have hh := price_sub (by omega) hd ha.le hq hb
  rwa [residual,samples_sub h (poly_bounded _ _),sub_sub_cancel] at hh


end Window
end Dual
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
