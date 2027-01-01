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

public import Papers.quantum_learning_and_measurement.LearnBridgeOrderedDual

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Parseval for a general bounded measurable lag kernel
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dual
namespace Window

/-- The period of length two is strictly positive. -/
local instance period_pos : Fact (0 < (2:ℝ)) := ⟨by norm_num⟩
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {p : ℕ} {a b M d u : ℝ} {F U : ℝ → ℂ} {f g : ℝ → E}
    {q r : ℤ → ℂ} {s : Finset ℤ}

/-- Fields of `Bounded` for parseval for a general bounded measurable lag kernel: `measurable`,
`limited`. -/
structure Bounded (F : ℝ → ℂ) : Prop where
  /-- `Bounded.measurable` has type `Measurable F`. -/
  measurable : Measurable F
  /-- `Bounded.limited` has type `∃ M : ℝ, ∀ t ∈ lags, ‖F t‖ ≤ M`. -/
  limited : ∃ M : ℝ, ∀ t ∈ lags, ‖F t‖ ≤ M

/-- `frequency` is given by `(1/2:ℝ) • ∫ t in lags, tone (-i) t * F t`. -/
def frequency (F : ℝ → ℂ) (i : ℤ) :=
  (1/2:ℝ) • ∫ t in lags, tone (-i) t * F t

/-- `energy` is given by `(1/2:ℝ) * ∫ t in lags, ‖F t‖^2`. -/
def energy (F : ℝ → ℂ) := (1/2:ℝ) * ∫ t in lags, ‖F t‖^2

theorem Bounded.mem (h : Bounded F) : MemLp F 2 (volume.restrict lags) := by
  obtain ⟨M,hm⟩ := h.limited
  let : IsFiniteMeasure (volume.restrict lags) := by unfold lags; infer_instance
  exact MemLp.of_bound h.measurable.aestronglyMeasurable M
    ((ae_restrict_mem measurableSet_Ioc).mono hm)

theorem Bounded.integrable (h : Bounded F) : IntegrableOn F lags := by
  let : IsFiniteMeasure (volume.restrict lags) := by unfold lags; infer_instance
  exact h.mem.integrable (by norm_num)

theorem Bounded.square (h : Bounded F) : IntegrableOn (fun t => ‖F t‖^2) lags := by
  simpa [IntegrableOn] using h.mem.integrable_norm_rpow (by simp) (by simp)

theorem Bounded.modulated (h : Bounded F) (i : ℤ) :
    IntegrableOn (fun t => tone i t * F t) lags :=
  h.integrable.bdd_mul (show AEStronglyMeasurable (tone i) _ from
    (wave_continuous _).aestronglyMeasurable) (Eventually.of_forall fun t => (tone_norm i t).le)

theorem frequency_eq (F : ℝ → ℂ) (i : ℤ) :
    frequency F i = AddCircle.fourierCoeffOn (show (-1:ℝ) < 1 by norm_num) F i := by
  rw [AddCircle.fourierCoeffOn_eq_integral,intervalIntegral.integral_of_le (by norm_num),
    show (1:ℝ) - -1 = 2 by norm_num]
  simp only [frequency,lags,fourier_tone,smul_eq_mul]

theorem parseval (h : Bounded F) :
    HasSum (fun i => ‖frequency F i‖^2) (energy F) := by
  have he := AddCircle.hasSum_sq_fourierCoeffOn (show (-1:ℝ) < 1 by norm_num) h.mem
  rw [intervalIntegral.integral_of_le (by norm_num),show (1:ℝ) - -1 = 2 by norm_num] at he
  simpa only [energy,lags,frequency_eq,one_div,smul_eq_mul] using he

theorem frequency_tone (i j : ℤ) : frequency (tone i) j = if j = i then 1 else 0 := by
  have h := congrFun (AddCircle.fourierCoeff_fourier (T := (2:ℝ)) i) j
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ (-1),show (-1:ℝ)+2 = 1 by norm_num,
    intervalIntegral.integral_of_le (by norm_num)] at h
  simpa only [frequency,lags,fourier_tone,smul_eq_mul,Pi.single_apply] using h


end Window
end Dual
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
