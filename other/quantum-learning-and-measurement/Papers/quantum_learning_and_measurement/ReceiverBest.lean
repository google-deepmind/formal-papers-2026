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

public import Papers.quantum_learning_and_measurement.ReceiverUnits
public import Papers.quantum_learning_and_measurement.ReceiverSchedule

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Normalized local precision of a class of reports
-/

noncomputable section
namespace QuantumLearning.Receiver

/-- Abbreviation for `(Direction → ℝ → ℝ) → ℝ → Prop`. -/
abbrev Experiments := (Direction → ℝ → ℝ) → ℝ → Prop

/-- `informationSet` is given by `{j | ∃ f s, P f s ∧ Selective f 1 ∧ j = 1 / (s - f (residual
fit) 0^2)}`. -/
def informationSet (P : Experiments) (fit : Point) : Set ℝ :=
  {j | ∃ f s, P f s ∧ Selective f 1 ∧ j = 1 / (s - f (residual fit) 0^2)}

/-- `best` is given by `sSup (informationSet P fit)`. -/
def best (P : Experiments) (fit : Point) := sSup (informationSet P fit)

/-- `normalized` is given by `Real.sqrt (best P fit) / reference`. -/
def normalized (P : Experiments) (fit : Point) := Real.sqrt (best P fit) / reference

/-- `Ceiling` is given by `∀ f s, P f s → Selective f 1 → 1 ≤ (s - f (residual fit) 0^2) * U`. -/
def Ceiling (P : Experiments) (fit : Point) (U : ℝ) :=
  ∀ f s, P f s → Selective f 1 → 1 ≤ (s - f (residual fit) 0^2) * U

variable {P : Experiments} {fit : Point} {U : ℝ}

theorem Ceiling.bounds (hc : Ceiling P fit U) (hu : 0 ≤ U) :
    ∀ j ∈ informationSet P fit, j ≤ U := by
  rintro j ⟨f,s,h,hs,rfl⟩
  have he := hc f s h hs
  have hv : 0 < s - f (residual fit) 0^2 := by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn hu)) (zero_lt_one.trans_le he)
  rw [div_le_iff₀ hv,mul_comm]
  exact he

theorem Ceiling.best_le (hc : Ceiling P fit U) (hu : 0 ≤ U) : best P fit ≤ U := by
  rcases Set.eq_empty_or_nonempty (informationSet P fit) with he|hne
  · rw [best,he,Real.sSup_empty]
    exact hu
  · exact csSup_le hne (hc.bounds hu)

theorem Ceiling.le_best {j : ℝ} (hc : Ceiling P fit U) (hu : 0 ≤ U)
    (hj : j ∈ informationSet P fit) : j ≤ best P fit :=
  le_csSup ⟨U,fun _ => hc.bounds hu _⟩ hj


theorem normalized_le {L D : ℕ} (hd : 0 < D) (h : best P fit ≤ precisionAt L D) :
    normalized P fit ≤ (L:ℝ) / D := by
  rw [normalized,div_le_iff₀ reference_pos,div_mul_eq_mul_div]
  exact Real.sqrt_le_iff.mpr ⟨div_nonneg
    (mul_nonneg (Nat.cast_nonneg _) reference_pos.le) (Nat.cast_pos.mpr hd).le,h⟩

theorem le_normalized {L D : ℕ} (hd : 0 < D) (h : precisionAt L D ≤ best P fit) :
    (L:ℝ) / D ≤ normalized P fit := by
  rw [normalized,le_div_iff₀ reference_pos,div_mul_eq_mul_div]
  exact (Real.le_sqrt (div_nonneg (mul_nonneg (Nat.cast_nonneg _) reference_pos.le)
    (Nat.cast_pos.mpr hd).le) ((sq_nonneg _).trans h)).mpr h

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
