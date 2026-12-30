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

public import Papers.quantum_learning_and_measurement.LearnBridgeBandInterpolation

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Bessel energy and direct local size of the same Fourier tests
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {a b c : ℝ} {I J : Set ℝ} {f g : ℝ → E}

open Bessel
namespace Dual

variable {p : ℕ} {d u r : ℝ} {q : ℤ → ℂ}

theorem negative_system :
    System (volume.restrict (Set.Ico (0:ℝ) 2)) (fun n : ℤ => tone (-n)) 2 :=
  ⟨zero_lt_two,fun i => tone_system.measurable (-i),fun i => tone_system.small (-i),
    fun i => tone_system.diag (-i),fun i j hij => tone_system.off (-i) (-j) (fun h =>
        hij (neg_injective h))⟩

/-- `localCoeff` is given by `∫ t in I, tone n t • f t`. -/
def localCoeff (I : Set ℝ) (f : ℝ → E) (n : ℤ) :=
  ∫ t in I, tone n t • f t

theorem coeff_int (h : Test I f a) (n : ℤ) :
    IntegrableOn (fun t => tone n t • f t) I :=
  h.integrable.bdd_smul (φ := tone n) 1
    ((wave_continuous _).aestronglyMeasurable)
    (Eventually.of_forall fun t => (tone_norm n t).le)

theorem coeff_bound (h : Test I f a) (n : ℤ) :
    ‖localCoeff I f n‖ ≤ volume.real I * a := by
  refine (norm_integral_le_of_norm_le (integrableOn_const h.finite) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem h.measurable] with t ht
    rw [norm_smul,tone_norm,one_mul]
    exact h.limited t ht
  rw [setIntegral_const,smul_eq_mul]

variable [CompleteSpace E]

theorem coeff_energy (h : Test I f a) (s : Finset ℤ) :
    ∑ i ∈ s, ‖localCoeff I f i‖^2 ≤ 2 * (volume.real I * a^2) := by
  have hh := h.bessel negative_system
    (Set.Ico_subset_Ico_right (by norm_num : (1:ℝ) ≤ 2)) s
  simpa only [coeff,tone_neg,starRingEnd_self_apply,localCoeff] using hh

theorem local_energy (h : Test I f a) (g' : Test J g b) (hi : volume.real I ≤ r)
    (hj : volume.real J ≤ r) (s : Finset ℤ) :
    ∑ i ∈ s, ‖localCoeff I f i‖ * ‖localCoeff J g i‖ ≤ 2*r*(a*b) := by
  refine (Real.sum_mul_le_sqrt_mul_sqrt s (fun i => ‖localCoeff I f i‖)
    (fun i => ‖localCoeff J g i‖)).trans ?_
  have h₀ : 0 ≤ r := measureReal_nonneg.trans hi
  have ea := (coeff_energy h s).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hi (sq_nonneg _)) zero_le_two)
  have eb := (coeff_energy g' s).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hj (sq_nonneg _)) zero_le_two)
  refine (mul_le_mul (Real.sqrt_le_sqrt ea) (Real.sqrt_le_sqrt eb)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [← mul_assoc,← mul_assoc,Real.sqrt_mul (by positivity : 0 ≤ 2*r),
    Real.sqrt_mul (by positivity : 0 ≤ 2*r),
    Real.sqrt_sq h.nonneg,Real.sqrt_sq g'.nonneg,mul_mul_mul_comm,Real.mul_self_sqrt (by
        positivity)]


end Dual
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
