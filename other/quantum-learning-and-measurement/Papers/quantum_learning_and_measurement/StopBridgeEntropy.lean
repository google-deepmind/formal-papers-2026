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

public import Papers.quantum_learning_and_measurement.StopBridgeArcRecord

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {h : ℕ} {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

/-- `klTerm` is given by `if p = 0 then ENNReal.ofReal q else if q = 0 then ⊤ else ENNReal.ofReal
(p * log (p / q) - p + q)`. -/
def klTerm (p q : ℝ) : ℝ≥0∞ :=
  if p = 0 then ENNReal.ofReal q
  else if q = 0 then ⊤
  else ENNReal.ofReal (p * log (p / q) - p + q)

/-- `divergence` is given by `∑ y, klTerm (P y) (Q y)`. -/
def divergence (P Q : Y → ℝ) : ℝ≥0∞ := ∑ y, klTerm (P y) (Q y)

theorem klTerm_zero (q : ℝ) : klTerm 0 q = ENNReal.ofReal q := by simp [klTerm]

theorem klTerm_singular (hp : 0 < a) : klTerm a 0 = ⊤ := by simp [klTerm,hp.ne']

theorem klTerm_same (p : ℝ) : klTerm p p = 0 := by
  by_cases hp : p = 0
  · simp [hp,klTerm]
  simp [klTerm,hp]

theorem klTerm_nonneg (hp : 0 ≤ a) (hq : 0 ≤ b) (hs : 0 < a → 0 < b) :
    0 ≤ a * log (a / b) - a + b := by
  rcases hp.eq_or_lt with hp | hp
  · simpa [← hp] using hq
  have hl := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hs hp) hp)) hp.le
  rw [show b/a = (a/b)⁻¹ from (inv_div _ _).symm, log_inv, mul_sub, inv_div,
    mul_div_cancel₀ _ hp.ne'] at hl
  linarith only [hl]

theorem klTerm_finite (hp : 0 ≤ a) (hs : 0 < a → 0 < b) :
    klTerm a b = ENNReal.ofReal (a * log (a / b) - a + b) := by
  rcases hp.eq_or_lt with hp | hp
  · simp [← hp,klTerm_zero]
  simp [klTerm,hp.ne',(hs hp).ne']

theorem divergence_same (P : Y → ℝ) : divergence P P = 0 := by simp [divergence,klTerm_same]

theorem divergence_eq {P Q : Y → ℝ} (hp : ∀ y, 0 ≤ P y) (hq : ∀ y, 0 ≤ Q y)
    (hP : ∑ y, P y = 1) (hQ : ∑ y, Q y = 1) (hs : ∀ y, 0 < P y → 0 < Q y) :
    divergence P Q = ENNReal.ofReal (∑ y, P y * log (P y / Q y)) := by
  simp only [divergence,fun y => klTerm_finite (hp y) (hs y)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => klTerm_nonneg (hp y) (hq y) (hs y)),
    Finset.sum_add_distrib,Finset.sum_sub_distrib,hP,hQ,sub_add_cancel]

end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
