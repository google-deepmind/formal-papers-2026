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

public import Papers.quantum_learning_and_measurement.LearnBridgeLeadingTerm

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Mixing complex weights and transporting coefficients by bounded maps
-/

open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Series

variable {R S x : ℝ} {m n k : ℕ}
  {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  {u v : ℕ → A}
  {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] {c : ℂ}

/-- `phase` is given by `c • u n`. -/
def phase (c : ℂ) (u : ℕ → A) (n : ℕ) := c • u n

/-- `mean` is given by `(2 : ℂ)⁻¹ • (u n + v n)`. -/
def mean (u v : ℕ → A) (n : ℕ) := (2 : ℂ)⁻¹ • (u n + v n)

theorem Controlled.phase (hu : Controlled u R) (hc : ‖c‖ ≤ 1) :
    Controlled (phase c u) R := by
  intro n
  rw [Series.phase, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (hu n)

theorem Controlled.mean (hu : Controlled u R) (hv : Controlled v R) :
    Controlled (mean u v) R := by
  intro n
  rw [Series.mean, norm_smul, norm_inv, Complex.norm_ofNat]
  exact (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add (hu n) (hv n))) (by positivity : (0:ℝ) ≤ 2⁻¹)).trans_eq
    (by ring)

theorem Controlled.linear (hu : Controlled u R) {L : A →L[ℂ] B} (hl : ∀ u, ‖L u‖ ≤ ‖u‖) :
    Controlled (fun n => L (u n)) R := fun n => (hl _).trans (hu n)

variable [CompleteSpace A]

theorem value_phase (c : ℂ) (hu : Controlled u R) (hx : |x| ≤ 1) :
    value (phase c u) x = c • value u x := by
  unfold value phase
  simp_rw [smul_comm ((x : ℂ)^_) c]
  exact ((hu.hasSum hx).const_smul c).tsum_eq

theorem value_mean (hu : Controlled u R) (hv : Controlled v S) (hx : |x| ≤ 1) :
    value (mean u v) x = (2 : ℂ)⁻¹ • (value u x + value v x) := by
  unfold value mean
  simp_rw [smul_comm ((x : ℂ)^_) (2 : ℂ)⁻¹, smul_add ((x : ℂ)^_)]
  exact (((hu.hasSum hx).add (hv.hasSum hx)).const_smul (2 : ℂ)⁻¹).tsum_eq

theorem value_linear (hu : Controlled u R) (L : A →L[ℂ] B) (hx : |x| ≤ 1) :
    value (fun n => L (u n)) x = L (value u x) := by
  have h := ((hu.hasSum hx).mapL L).tsum_eq
  simp only [map_smul] at h
  exact h


end QuantumLearning.Control.Series
end

end Papers.quantum_learning_and_measurement
