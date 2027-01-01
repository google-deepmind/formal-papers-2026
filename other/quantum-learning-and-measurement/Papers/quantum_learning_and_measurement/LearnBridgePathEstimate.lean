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

public import Papers.quantum_learning_and_measurement.LearnBridgeSpinPath
public import Papers.quantum_learning_and_measurement.LearnBridgeEnvelopeDensity

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Local gate approximation with a jointly integrable error budget
-/

open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Spin

open Series Probe Volterra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a b l r t x : ℝ} {j : Fin 3} {g : Choice} {M : Bath E a} {f : ℝ → ℝ}
variable {u v δ ε : ℝ} {w : ℝ → ℝ}
open Set

theorem focus_difference (M : Bath E a) (j : Fin 3) (hf : Envelope f) (hx : |x| ≤ 1)
    (hw : IntegrableOn w (Ico l r)) (he : ∀ t ∈ Ico l r, |x - f t| ≤ w t) :
    ‖(∫ t in Ico l r, (lottery j hx).average (fun g => dressed M j g t)) -
      (∫ t in Ico l r, focus M j f t)‖ ≤ a * ∫ t in Ico l r, w t := by
  have hg := focus_generator M j (f := fun _ => x) ⟨measurable_const, fun _ => hx⟩
  simp_rw [isolate_generator]
  change ‖(∫ t in Ico l r, focus M j (fun _ => x) t) - _‖ ≤ _
  rw [← integral_sub (Probe.Generator.local_integrable hg _ _)
    (Probe.Generator.local_integrable (focus_generator M j hf) _ _), ← integral_const_mul]
  refine norm_integral_le_of_norm_le (Integrable.const_mul hw a) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
  rw [focus, focus, ← sub_smul, norm_smul, Real.norm_eq_abs, mul_comm a]
  have hb := (component_bound 2 (M.field j t)).trans (M.bound j t)
  exact mul_le_mul (he t ht) hb (norm_nonneg _) ((abs_nonneg _).trans (he t ht))

/-- `cost` is given by `2*(6*a)^2*Real.exp (6*a)`. -/
def cost (a : ℝ) := 2*(6*a)^2*Real.exp (6*a)

theorem cost_nonneg (a : ℝ) : 0 ≤ cost a := by unfold cost; positivity

theorem small_tail (ha : 0 ≤ a) (h₁ : 0 ≤ t) (h₂ : t ≤ δ) (hδ : δ ≤ 1) :
    2 * tail (6*a*t) 2 ≤ cost a * δ * t := by
  have he := Real.exp_le_exp.mpr
    (mul_le_of_le_one_right (by positivity : 0 ≤ 6*a) (h₂.trans hδ))
  refine (mul_le_mul_of_nonneg_left (tail_growth (by positivity : 0 ≤ 6*a*t) 2)
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  calc
    _ ≤ cost a * t * t := by
      unfold cost
      rw [show 2 * ((6*a*t)^2 * Real.exp (6*a*t)) =
        2*(6*a)^2*Real.exp (6*a*t)*t*t by ring]
      gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (cost_nonneg _)) h₁

theorem single_pulse (M : Bath E a) (j : Fin 3) (hf : Envelope f) (hx : |x| ≤ 1)
    (hl : l ≤ r) (hw : IntegrableOn w (Ico l r)) (he : ∀ t ∈ Ico l r, |x - f t| ≤ w t)
    (hr : r - l ≤ δ) (hδ : δ ≤ 1) :
    ‖(Path.pulse hl j hx).read M - channel (focus M j f) l r‖ ≤
      cost a * δ * (r-l) + 2*a * ∫ t in Ico l r, w t := by
  have hd := mix_error (lottery j hx) (dressed_generator M j) (dressed_skew M j)
    (focus_generator M j hf) (focus_skew _ _ _) hl
  rw [show 2*(3*a) = 6*a by ring] at hd
  have ha := (weighted_generator M j hf).nonneg
  refine hd.trans (add_le_add (small_tail ha (sub_nonneg.mpr hl) hr hδ) ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (focus_difference M j hf hx hw he) zero_le_two


end QuantumLearning.Control.Spin
end

end Papers.quantum_learning_and_measurement
