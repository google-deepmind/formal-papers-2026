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

public import Papers.quantum_learning_and_measurement.LearnBridgeResponseIncrement
public import Papers.quantum_learning_and_measurement.LearnBridgeGaussianRate

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A common bounded control interrogating classical single-frequency Gaussian lines
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Lines
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Volterra
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G r a b : ℝ} {I : Type} [Fintype I] {u : I → ℤ}

/-- `Located` is given by `Function.Injective u ∧ ∀ i, 0 < u i`. -/
def Located (u : I → ℤ) := Function.Injective u ∧ ∀ i, 0 < u i

/-- Abbreviation for `ℝ × ℝ`. -/
abbrev Seed := ℝ × ℝ

/-- `phase` is given by `⟨g.1,g.2⟩`. -/
def phase (g : Seed) : ℂ := ⟨g.1,g.2⟩

/-- `waveAt` is given by `(phase g * conj (harmonic 1 n t)).re`. -/
def waveAt (g : Seed) (n : ℤ) (t : ℝ) := (phase g * conj (harmonic 1 n t)).re

theorem waveAt_eq (g : Seed) (n : ℤ) (t : ℝ) :
    waveAt g n t = g.1 * Real.cos (2*Real.pi*n*t) + g.2 * Real.sin (2*Real.pi*n*t) := by
  simp only [waveAt,phase,Complex.mul_re,Complex.conj_re,Complex.conj_im,harmonic,div_one,
    wave,mul_right_comm _ Complex.I,← Complex.ofReal_mul,Complex.exp_ofReal_mul_I_im,
    Complex.exp_ofReal_mul_I_re,mul_neg,sub_neg_eq_add]

theorem waveAt_continuous (n : ℤ) : Continuous (fun p : Seed × ℝ => waveAt p.1 n p.2) := by
  simp only [waveAt_eq]
  fun_prop

theorem phase_sq (g : Seed) : ‖phase g‖^2 = g.1^2 + g.2^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [phase,sq]

theorem waveAt_le (g : Seed) (n : ℤ) (t : ℝ) : |waveAt g n t| ≤ ‖phase g‖ := by
  refine (Complex.abs_re_le_norm _).trans_eq ?_
  rw [norm_mul,Complex.norm_conj,harmonic,wave_norm,mul_one]

theorem waveAt_expand (g : Seed) (n : ℤ) (t : ℝ) :
    (waveAt g n t : ℂ) = phase g/2 * conj (harmonic 1 n t) +
      conj (phase g)/2 * conj (harmonic 1 (-n) t) := by
  rw [waveAt,Complex.re_eq_add_conj,map_mul,starRingEnd_self_apply]
  have e : conj (harmonic 1 (-n) t) = harmonic 1 n t := by
    simp only [harmonic,wave_conj,Int.cast_neg,mul_neg,div_one,neg_neg]
  rw [e]
  ring

/-- Fields of `Setting` for A common bounded control interrogating classical single-frequency
Gaussian lines: `input`, `unit`, `field`, `strong`, `hermitian`, `small`. -/
structure Setting (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : ℝ) where
  /-- `Setting.input` has type `H`. -/
  input : H
  /-- `Setting.unit` has type `‖input‖ = 1`. -/
  unit : ‖input‖ = 1
  /-- `Setting.field` has type `ℝ → Op H`. -/
  field : ℝ → Op H
  /-- `Setting.strong` has type `StronglyMeasurable field`. -/
  strong : StronglyMeasurable field
  /-- `Setting.hermitian` has type `∀ t, star (field t) = field t`. -/
  hermitian : ∀ t, star (field t) = field t
  /-- `Setting.small` has type `∀ t, ‖field t‖ ≤ G`. -/
  small : ∀ t, ‖field t‖ ≤ G

namespace Setting
variable (D : Setting H G) (g : Seed)

/-- `base` is given by `-Complex.I • D.field t`. -/
def base (t : ℝ) := -Complex.I • D.field t

/-- `drive` is given by `waveAt g n t • D.base t`. -/
def drive (n : ℤ) (t : ℝ) : Op H := waveAt g n t • D.base t

include D in
theorem nonneg : 0 ≤ G := (norm_nonneg _).trans (D.small 0)

theorem base_strong : StronglyMeasurable D.base := D.strong.const_smul (-Complex.I)

theorem base_le (t : ℝ) : ‖D.base t‖ ≤ G := by
  rw [base,norm_smul,norm_neg,Complex.norm_I,one_mul]
  exact D.small _

theorem base_skew : Skew D.base := by
  intro t
  simp only [base,star_smul,D.hermitian,star_neg,Complex.star_def,Complex.conj_I,
    neg_neg,neg_smul]

theorem driven (n : ℤ) : Generator (D.drive g n) (‖phase g‖ * G) where
  measurable := ((waveAt_continuous n).comp
    ((continuous_const (y := g)).prodMk continuous_id)).stronglyMeasurable.smul D.base_strong
  limited t := by
    rw [drive,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (waveAt_le _ _ _) (D.base_le _) (norm_nonneg _) (norm_nonneg _)

theorem skew (n : ℤ) : Skew (D.drive g n) := by
  intro t
  rw [drive,star_smul,star_trivial,D.base_skew,smul_neg]


end Setting
end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
