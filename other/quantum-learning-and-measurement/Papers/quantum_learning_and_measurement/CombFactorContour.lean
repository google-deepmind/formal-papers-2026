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

public import Papers.quantum_learning_and_measurement.CombFactorCayley

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The real-line cost of a normalized analytic response

Cancellation of a second-order Taylor remainder gives the real-line
integral directly. Pairing frequencies x and −x avoids any principal
value integrals for the first-order term.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open MeasureTheory Filter Metric Real
open scoped Topology

variable {κ : ℝ} {f : ℂ → ℂ}

/-- Multiply by the complex quadratic zero and restrict to real frequencies. -/
def weighted (κ : ℝ) (f : ℂ → ℂ) (x : ℝ) : ℂ :=
  (cayley κ x - 1)^2 * f (cayley κ x)

theorem weighted_integrable (hk : 0 < κ) (hf : ContinuousOn f disk) :
    Integrable (weighted κ f) := by
  obtain ⟨C, hc⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hf
  have hcont : Continuous (weighted κ f) :=
    (((cayley_continuous hk).sub continuous_const).pow 2).mul
      (hf.comp_continuous (cayley_continuous hk) (cayley_disk hk))
  apply ((chord_integrable hk).mul_const C).mono' hcont.aestronglyMeasurable
  filter_upwards with x
  rw [weighted, norm_mul, norm_pow, chord]
  exact mul_le_mul_of_nonneg_left (hc _ (cayley_disk hk x)) (sq_nonneg _)

/-- Compactness gives a slightly larger open disk for the primitive. -/
theorem primitive_disk (hf : AnalyticOnNhd ℂ f disk) :
    ∃ g : ℂ → ℂ, ∀ z ∈ disk, HasDerivAt g (f z) z := by
  obtain ⟨e, he, h⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open
    (isOpen_analyticAt ℂ f) (show disk ⊆ {z | AnalyticAt ℂ f z} from fun _ => hf _)
  rw [thickening_closedBall he zero_le_one] at h
  have hd : DifferentiableOn ℂ f (ball 0 (e + 1)) :=
    fun z hz => (show AnalyticAt ℂ f z from h hz).differentiableWithinAt
  obtain ⟨g, hg⟩ := hd.isExactOn_ball
  exact ⟨g, fun z hz => hg z (closedBall_subset_ball (lt_add_of_pos_left _ he) hz)⟩

theorem integral_weighted (hk : 0 < κ) (hf : AnalyticOnNhd ℂ f disk) :
    (∫ x, weighted κ f x) = 0 := by
  obtain ⟨g, hg⟩ := primitive_disk hf
  let c := -(2 * (κ : ℂ) * Complex.I)
  let F := fun x => c * g (cayley κ x)
  have hd : ∀ x : ℝ, HasDerivAt F (weighted κ f x) x := by
    intro x
    have h := ((hg _ (cayley_disk hk x)).comp x (cayley_hasDerivAt hk x)).const_mul c
    convert! h using 1
    rw [weighted, cayley_sub hk, div_pow]
    dsimp [c]
    ring
  have ht : ∀ l, Tendsto abs l atTop → Tendsto F l (𝓝 (c * g 1)) :=
    fun _ hl => ((hg 1 one_disk).continuousAt.tendsto.comp (cayley_tendsto hk hl)).const_mul c
  rw [integral_of_hasDerivAt_of_tendsto hd (weighted_integrable hk hf.continuousOn)
    (ht _ tendsto_abs_atBot_atTop) (ht _ tendsto_abs_atTop_atTop), sub_self]

theorem quadratic_remainder (f : ℂ → ℂ) (z : ℂ) :
    (z - 1)^2 * dslope (dslope f 1) 1 z = f z - f 1 - (z - 1) * deriv f 1 := by
  have h := sub_smul_dslope (dslope f 1) 1 z
  have h' := sub_smul_dslope f 1 z
  rw [smul_eq_mul, dslope_same] at h
  rw [smul_eq_mul] at h'
  rw [sq, mul_assoc, h, mul_sub, h']

/-- Contour cancellation for a function with a zero of order at least two. -/
theorem integral_double_zero (hk : 0 < κ) (hf : AnalyticOnNhd ℂ f disk)
    (h0 : f 1 = 0) (h1 : deriv f 1 = 0) :
    Integrable (fun x => f (cayley κ x)) ∧ (∫ x, f (cayley κ x)) = 0 := by
  have he : (fun x => f (cayley κ x)) = weighted κ (dslope (dslope f 1) 1) := by
    funext x
    rw [weighted, quadratic_remainder, h0, h1, mul_zero, sub_zero, sub_zero]
  have hr := (hf.dslope 1).dslope 1
  rw [he]
  exact ⟨weighted_integrable hk hr.continuousOn, integral_weighted hk hr⟩

/-- The real-line boundary formula for the squared distance to a unit
reference. The scalar f is the overlap with the reference, d the distance
squared. Only the nonnegativity and polarization identity for d are used. -/
theorem boundary_cost (hk : 0 < κ) (hf : AnalyticOnNhd ℂ f disk)
    (d : ℝ → ℝ) (hd : ∀ x, 0 ≤ d x)
    (he : ∀ x, d x = -2 * (f (cayley κ x) - f 1).re) :
    Integrable d ∧ (∫ x, d x) / (2 * π) = 2 * κ * (deriv f 1).re := by
  let r := dslope (dslope f 1) 1
  let a := fun x => (weighted κ r x).re
  have hr : AnalyticOnNhd ℂ r disk := (hf.dslope 1).dslope 1
  have hw := weighted_integrable hk hr.continuousOn
  have ha : Integrable a := hw.re
  have ha0 : (∫ x, a x) = 0 := by
    calc
      _ = (∫ x, weighted κ r x).re := integral_re hw
      _ = 0 := by rw [integral_weighted hk hr, Complex.zero_re]
  have hp : (fun x => d x + d (-x)) =
      fun x => -2 * (a x + a (-x)) + (2 * (deriv f 1).re) * chord κ x := by
    funext x
    have hh := congrArg (fun z : ℂ => (z * deriv f 1).re) (cayley_pair hk x)
    rw [add_mul, Complex.add_re, neg_mul, Complex.neg_re, Complex.mul_re (chord κ x : ℂ), 
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hh
    dsimp only [a, r, weighted]
    rw [he x, he (-x), quadratic_remainder, quadratic_remainder,
      Complex.sub_re (f _ - _), Complex.sub_re (f _ - _)]
    linarith only [hh]
  have hi : Integrable (fun x => -2 * (a x + a (-x))) :=
    (ha.add ha.comp_neg).const_mul (-2 : ℝ)
  have hj := (chord_integrable hk).const_mul (2 * (deriv f 1).re)
  have hsum : Integrable (fun x => d x + d (-x)) := hp.symm ▸ hi.add hj
  have hcont : Continuous d := by
    rw [funext he]
    have hc := hf.continuousOn.comp_continuous (cayley_continuous hk) (cayley_disk hk)
    exact continuous_const.mul (hc.sub continuous_const).re
  have hint : Integrable d := by
    apply hsum.mono' hcont.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (hd x)]
    exact le_add_of_nonneg_right (hd _)
  refine ⟨hint, ?_⟩
  have hh := congrArg (fun g : ℝ → ℝ => ∫ x, g x) hp
  rw [integral_add hint hint.comp_neg, integral_neg_eq_self, integral_add hi hj,
    integral_const_mul, integral_add ha ha.comp_neg, integral_neg_eq_self, ha0,
    integral_const_mul, integral_chord hk] at hh
  apply (div_eq_iff (by positivity : (2 : ℝ) * π ≠ 0)).mpr
  linarith only [hh]

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
