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

public import Papers.quantum_learning_and_measurement.LearnBridgeCutoff

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Separate extraction of the two measured quadratures
-/

open Finset Metric
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control

variable {a b z : ℂ} {k n : ℕ} {B : ℝ} {p : ℕ → ℂ}

variable {δ R : ℝ}

/-- `Observed` is given by `(∀ j, ‖p j‖ ≤ majorant 2 R j) ∧ ∀ x : ℝ, |x| ≤ 1 → |(∑' j, p j * (x :
ℂ)^j).re| ≤ 2*δ ∧ |(∑' j, p j * (x : ℂ)^j).im| ≤ 2*δ`. -/
def Observed (p : ℕ → ℂ) (R δ : ℝ) :=
  (∀ j, ‖p j‖ ≤ majorant 2 R j) ∧
  ∀ x : ℝ, |x| ≤ 1 →
    |(∑' j, p j * (x : ℂ)^j).re| ≤ 2*δ ∧ |(∑' j, p j * (x : ℂ)^j).im| ≤ 2*δ

theorem Observed.real_part (hp : Observed p R δ) :
    Signal (fun j => (p j).re) R δ := by
  constructor
  · intro j
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (hp.1 j)
  intro x hx
  have ht := (majorant_sum 2 R).summable.of_norm_bounded (scaled_coefficients hx hp.1)
  have hh := (hp.2 x hx).1
  rw [Complex.re_tsum ht] at hh
  have he : (∑' j, ((p j).re : ℂ) * (x : ℂ)^j) =
      ↑(∑' j, (p j * (x : ℂ)^j).re) := by
    rw [Complex.ofReal_tsum]
    exact tsum_congr fun j => by simp [← Complex.ofReal_pow]
  rw [he, Complex.norm_real, Real.norm_eq_abs]
  exact hh

theorem Observed.imag_part (hp : Observed p R δ) :
    Signal (fun j => (p j).im) R δ := by
  constructor
  · intro j
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (Complex.abs_im_le_norm _).trans (hp.1 j)
  intro x hx
  have ht := (majorant_sum 2 R).summable.of_norm_bounded (scaled_coefficients hx hp.1)
  have hh := (hp.2 x hx).2
  rw [Complex.im_tsum ht] at hh
  have he : (∑' j, ((p j).im : ℂ) * (x : ℂ)^j) =
      ↑(∑' j, (p j * (x : ℂ)^j).im) := by
    rw [Complex.ofReal_tsum]
    exact tsum_congr fun j => by simp [← Complex.ofReal_pow]
  rw [he, Complex.norm_real, Real.norm_eq_abs]
  exact hh

theorem quadratures (hR : 0 ≤ R) (hp : Observed p R δ) (hδ : 0 ≤ δ)
    (hk₁ : 0 < k) (hk : 2 * Real.exp (2 * R) / 2 ^ k ≤ δ) (n : ℕ) :
    |(p n).re| ≤ 3 * δ * Real.exp 1 * (k : ℝ)^n ∧
    |(p n).im| ≤ 3 * δ * Real.exp 1 * (k : ℝ)^n := by
  have hr := extract hR hp.real_part hδ hk₁ hk n
  have hi := extract hR hp.imag_part hδ hk₁ hk n
  rw [Complex.norm_real, Real.norm_eq_abs] at hr hi
  exact ⟨hr,hi⟩


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
