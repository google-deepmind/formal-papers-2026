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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkChernoff

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Background, signal and a common exponential tilt
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Dark
open Calibration ProductTest Samples

variable {I X : Type} [Fintype I] [Fintype X] {Y : I → Type} [∀ i, Fintype (Y i)]
  {L : Law X} {f : X → ℝ} {p : Set.Icc (0 : ℝ) 1} {k j r : ℕ}
  {B : BinaryDevice} {q a b c d h δ ε : ℝ}

variable {R u A : ℝ}

open scoped Classical in
/-- `rateLog` is given by `Real.log (1+t/a)`. -/
def rateLog (t a : ℝ) := Real.log (1+t/a)

open scoped Classical in
theorem rateLog_pos (ht : 0 < t) (ha : 0 < a) : 0 < rateLog t a :=
  Real.log_pos (by linarith [div_pos ht ha])

open scoped Classical in
theorem rateLog_exact (ht : 0 < t) (ha : 0 < a) :
    a * (Real.exp (rateLog t a) - 1) = t := by
  rw [rateLog,Real.exp_log (by positivity),add_sub_cancel_left,mul_div_cancel₀ _ ha.ne']

open scoped Classical in
theorem rateLog_bound (ht : 0 < t) (ha : 0 ≤ a) (hx : a = 0 ∨ x ≤ rateLog t a) :
    a * (Real.exp x - 1) ≤ t := by
  rcases ha.eq_or_lt with ha | ha
  · simpa [← ha] using ht.le
  calc
    _ ≤ a * (Real.exp (rateLog t a) - 1) := by gcongr; exact hx.resolve_left ha.ne'
    _ = _ := rateLog_exact ht ha

open scoped Classical in
theorem rateLog_exp (ht : 0 < t) (ha : 0 < a) :
    Real.exp (-rateLog t a) ≤ a/t := by
  rw [Real.exp_neg,rateLog,Real.exp_log (by positivity),inv_le_iff_one_le_mul₀ (by positivity)]
  field_simp
  linarith

open scoped Classical in
theorem tilt (ht : 0 < t) (ha : 0 ≤ a) (hu : 0 ≤ u)
    (hR : 0 ≤ R) (hc : 1 ≤ c * t) (hr : 0 < a → R ≤ c * t * rateLog t a) :
    ∃ x : ℝ, 0 ≤ x ∧ a * (Real.exp x - 1) ≤ t ∧ u * (Real.exp x - 1) ≤ t ∧
      Real.exp (-(c*t*x)) ≤ Real.exp (-R) + u/t := by
  have hc' : 0 < c*t := lt_of_lt_of_le zero_lt_one hc
  let y := R/(c*t)
  have hy : 0 ≤ y := div_nonneg hR hc'.le
  have hby : a = 0 ∨ y ≤ rateLog t a := by
    rcases ha.eq_or_lt with h | h
    · exact Or.inl h.symm
    exact Or.inr ((div_le_iff₀' hc').mpr (hr h))
  by_cases huy : u = 0 ∨ y ≤ rateLog t u
  · refine ⟨y,hy,rateLog_bound ht ha hby,rateLog_bound ht hu huy,?_⟩
    rw [show c*t*y = R from mul_div_cancel₀ R hc'.ne']
    exact le_add_of_nonneg_right (div_nonneg hu ht.le)
  push Not at huy
  have hu' := lt_of_le_of_ne hu (Ne.symm huy.1)
  have hp := rateLog_pos ht hu'
  refine ⟨rateLog t u,hp.le,rateLog_bound ht ha
    (hby.imp_right (huy.2.le.trans ·)),(rateLog_exact ht hu').le,?_⟩
  refine le_trans (Real.exp_le_exp.mpr (neg_le_neg (le_mul_of_one_le_left hp.le hc))) ?_
  exact le_add_of_nonneg_of_le (Real.exp_pos _).le (rateLog_exp ht hu')


end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
