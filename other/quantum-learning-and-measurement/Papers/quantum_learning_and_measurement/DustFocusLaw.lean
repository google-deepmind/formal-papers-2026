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

public import Papers.quantum_learning_and_measurement.DustFocusProbability

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Strict focusing for the two signs and the one-sided isotropic case
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Focus

open Set MeasureTheory Matrix
open scoped Matrix.Norms.Operator

variable {T t : ℝ} {S : Mat} {K L : ℝ → Mat} (p : Path T S K)

open scoped Real

variable {R : ℝ} {y₀ y₁ y₂ : ℂ} {k : ℂ → ℝ}

theorem probability_ratio (q : Path T S L) (ht : 0 ≤ T)
    (hr : 0 < R) (hk : Integrable k) (hpos : 0 < ∫ z, k z)
    (h₀ : Includes R k (p.J T) y₀) (h₁ : Includes R k (q.J T) y₁) :
    Real.log (probability R k (q.J T) y₁ / probability R k (p.J T) y₀) =
    (∫ s in (0:ℝ)..T, cost p q s) - ∫ s in (0:ℝ)..T, tested p (fun u => L u-K u) s := by
  have h := right_mem_Icc.mpr ht
  have hp := p.regular T h
  have hq := q.regular T h
  have ha : 0 < (∫ z, k z)/(π*R^2) := by positivity
  rw [affine hr hk hp h₀,affine hr hk hq h₁,← log_difference p q ht,areaLog,areaLog,
    ← Real.log_div hp.ne' hq.ne']
  congr 1
  field_simp

variable {F : ℝ → Mat} (plus : Path T S (K + F)) (minus : Path T S (K - F))

theorem focusing (ht : 0 < T) (hn : ∃ t ∈ Icc 0 T, F t ≠ 0)
    (hr : 0 < R) (hk : Integrable k) (hpos : 0 < ∫ z, k z)
    (h₀ : Includes R k (p.J T) y₀) (h₁ : Includes R k (plus.J T) y₁)
    (h₂ : Includes R k (minus.J T) y₂) :
    probability R k (p.J T) y₀ <
      Real.sqrt (probability R k (plus.J T) y₁ * probability R k (minus.J T) y₂) := by
  have h := right_mem_Icc.mpr ht.le
  have hp := p.regular T h
  have hq := plus.regular T h
  have hs := minus.regular T h
  have ha : 0 < (∫ z, k z)/(π*R^2) := by positivity
  rw [affine hr hk hp h₀,affine hr hk hq h₁,affine hr hk hs h₂]
  apply Real.lt_sqrt_of_sq_lt
  rw [div_pow,div_mul_div_comm,← sq]
  exact div_lt_div_of_pos_left (by positivity) (mul_pos hq hs) (sign_gap p plus minus ht hn)

theorem both_increase (ht : 0 < T) (hn : ∃ t ∈ Icc 0 T, F t ≠ 0)
    (hi : Isotropic p) (hz : ∀ t ∈ Icc 0 T, trace (F t) = 0)
    (hr : 0 < R) (hk : Integrable k) (hpos : 0 < ∫ z, k z)
    (h₀ : Includes R k (p.J T) y₀) (h₁ : Includes R k (plus.J T) y₁)
    (h₂ : Includes R k (minus.J T) y₂) :
    probability R k (p.J T) y₀ < probability R k (plus.J T) y₁ ∧
    probability R k (p.J T) y₀ < probability R k (minus.J T) y₂ := by
  have h := right_mem_Icc.mpr ht.le
  have hq := plus.regular T h
  have hs := minus.regular T h
  have ha : 0 < (∫ z, k z)/(π*R^2) := by positivity
  rw [affine hr hk (p.regular T h) h₀,affine hr hk hq h₁,affine hr hk hs h₂]
  obtain ⟨c,d⟩ := each_sign p plus minus ht hn hi hz
  exact ⟨div_lt_div_of_pos_left ha hq c,div_lt_div_of_pos_left ha hs d⟩

end QuantumLearning.Receiver.Grain.Focus


end

end Papers.quantum_learning_and_measurement
