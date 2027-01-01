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

public import Papers.quantum_learning_and_measurement.StopBridgeBayesIntegral

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Real Finset Filter MeasureTheory
open scoped Topology
noncomputable section
namespace QuantumLearning.StopBridge.Circle

variable {Ω ι : Type} [Fintype Ω] [Fintype ι]
  {P : Ω → ℝ → ℝ} {g : Ω → ℝ} {J a b x y t θ : ℝ} {m k n L : ℕ}


theorem average_cauchy {u w : ℝ → ℝ} (hu : Integrates u) (hw : Integrates w)
    (hh : ∀ θ, u θ ^ 2 ≤ J * w θ) :
    average u ^ 2 ≤ J * average w := by
  let a := average u
  have he := average_mono ((hu.const_mul (2*a)).sub (intervalIntegrable_const (c := a^2)))
    (hw.const_mul J) (fun t => show 2 * a * u t - a^2 ≤ J * w t from
      (by linarith only [hh t,sq_nonneg (u t - a)]))
  rw [average_sub (hu.const_mul _) intervalIntegrable_const,average_mul,average_const,
    average_mul] at he
  dsimp only [a] at he
  linarith only [he]

namespace Model

theorem periodic_information (h : Model P J) (g : Ω → ℝ) :
    (1 - bayes P g / 2)^2 ≤ J * bayes P g := by
  rw [← h.identity]
  exact average_cauchy (h.cross_integrates _) ((h.risk_continuous _).intervalIntegrable _ _)
    (h.score_sq _)

theorem bayes_lower (h : Model P J) (g : Ω → ℝ) : 1 / (1+J) ≤ bayes P g := by
  have hp := h.bound_nonneg
  apply (div_le_iff₀ (by positivity : 0 < 1+J)).mpr
  linarith only [h.periodic_information g,sq_nonneg (bayes P g)]

theorem worst_lower (h : Model P J) {d : ℝ → ℝ} (hd : Loss d)
    (g : Ω → ℝ) (hu : ∀ θ, risk d P g θ ≤ b) : 1 / (1+J) ≤ b := by
  have hh := average_mono ((h.risk_continuous g).intervalIntegrable _ _)
    (intervalIntegrable_const (c := b)) (fun θ => (h.risk_sandwich hd g θ).2.1.trans (hu θ))
  rw [average_const] at hh
  exact (h.bayes_lower g).trans hh

theorem at_some_angle (h : Model P J) {d : ℝ → ℝ} (hd : Loss d)
    (g : Ω → ℝ) : ∃ θ ∈ Set.Icc 0 (2*π), 1 / (1+J) ≤ risk d P g θ := by
  obtain ⟨θ,hm,hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr Real.two_pi_pos.le)
    (h.risk_continuous g).continuousOn
  refine ⟨θ,hm,(h.bayes_lower g).trans (le_trans ?_ (h.risk_sandwich hd g θ).2.1)⟩
  have hh := intervalIntegral.integral_mono_on Real.two_pi_pos.le
    ((h.risk_continuous g).intervalIntegrable (μ := volume) _ _)
    (intervalIntegrable_const (c := risk chord P g θ)) (fun _ ht => hmax ht)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm (2*π)] at hh
  exact (div_le_iff₀ Real.two_pi_pos).mpr hh

end Model
end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
