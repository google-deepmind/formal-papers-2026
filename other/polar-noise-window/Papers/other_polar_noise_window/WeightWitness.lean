/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/
module

/- Source paper attribution (adapted work):
Samuil Petkov, A Sharp Noise Window for Polar Filtering (28 December 2026).
https://hexagonmath.org/2612.10473v1
CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The two-point law below supplies explicit witnesses for the paper's noise assumptions.
-/

public import Papers.other_polar_noise_window.Realization
public import Mathlib.MeasureTheory.MeasurableSpace.Instances

/-!
# A two-point experiment for the sharp weight-noise window

A single fair sign multiplies the identity matrix by the square root of the noise level.
The mean vanishes, and the Gram matrix is exactly the required covariance at both atoms.
In the conditional experiment a separate coin chooses the exceptional spectral index.
The same inner law works for either design.
-/

namespace Papers.other_polar_noise_window

@[expose] public section

namespace WeightWitness

open Matrix MeasureTheory Realization Risk
open scoped ENNReal

noncomputable section

/-- Two atoms of equal mass. -/
def fair : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false

/-- The probability normalization of the two-point experiment. -/
theorem fair_probability : IsProbabilityMeasure fair := by
  constructor
  simpa [fair, div_eq_mul_inv] using ENNReal.add_halves 1

/-- Each atom has strictly positive mass. -/
theorem fair_atom (b : Bool) : 0 < fair {b} := by
  cases b <;> simp [fair]

private lemma half_integrable (f : Bool → ℝ) (b : Bool) :
    Integrable f ((2 : ℝ≥0∞)⁻¹ • Measure.dirac b) :=
  (integrable_dirac (by simp)).smul_measure (ENNReal.inv_ne_top.mpr two_ne_zero)

/-- Finite expectations, with integrability established before splitting the integral. -/
theorem average (f : Bool → ℝ) :
    Integrable f fair ∧ (∫ b, f b ∂fair) = (f true + f false) / 2 := by
  have ht := half_integrable f true
  have hf := half_integrable f false
  refine ⟨ht.add_measure hf, ?_⟩
  rw [fair, integral_add_measure ht hf, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul,
    smul_eq_mul]
  ring

/-- A signed scalar multiple of the identity in the given dimension. -/
def noise (T : ℕ) (ν : ℝ) (b : Bool) : Matrix (Fin T) (Fin T) ℝ :=
  (if b then Real.sqrt ν else -Real.sqrt ν) • (1 : Matrix (Fin T) (Fin T) ℝ)

variable {T : ℕ} {ν : ℝ}

/-- The two matrices differ whenever the noise is positive and the dimension is nonzero. -/
theorem distinct (p : Fin T) (hν : 0 < ν) : noise T ν true ≠ noise T ν false := by
  intro h
  have he := congrArg (fun A : Matrix (Fin T) (Fin T) ℝ => A p p) h
  simp [noise] at he
  linarith [Real.sqrt_pos.mpr hν]

/-- Entrywise expectation of the noise. -/
theorem centered (T : ℕ) (ν : ℝ) : Law.HasMean fair (noise T ν) 0 := by
  intro i j
  obtain ⟨hi, hv⟩ := average (fun b => noise T ν b i j)
  refine ⟨hi, hv.trans ?_⟩
  simp [noise]

/-- Both signs have the same Gram matrix. -/
theorem gram (T : ℕ) (hν : 0 < ν) (b : Bool) :
    (noise T ν b)ᵀ * noise T ν b = ν • (1 : Matrix (Fin T) (Fin T) ℝ) := by
  let a := if b then Real.sqrt ν else -Real.sqrt ν
  have ha : a * a = ν := by
    unfold a
    split
    · exact Real.mul_self_sqrt hν.le
    · rw [neg_mul_neg, Real.mul_self_sqrt hν.le]
  change (a • (1 : Matrix (Fin T) (Fin T) ℝ))ᵀ * (a • 1) = _
  rw [transpose_smul, transpose_one, Matrix.smul_mul, Matrix.one_mul, smul_smul, ha]

/-- Entrywise expectation of the Gram matrix. -/
theorem covariance (T : ℕ) (hν : 0 < ν) :
    Law.HasMean fair (fun b => (noise T ν b)ᵀ * noise T ν b)
      (ν • (1 : Matrix (Fin T) (Fin T) ℝ)) := by
  intro i j
  obtain ⟨hi, hv⟩ := average (fun b => ((noise T ν b)ᵀ * noise T ν b) i j)
  refine ⟨hi, hv.trans ?_⟩
  rw [gram T hν, gram T hν]
  ring

/-- The sharp interval and its exact midpoint for a concrete law and design. -/
theorem sharp (hT : 3 ≤ T) (p : Fin T) (hν : 0 < ν) :
    let R := Realization.loss p fair (noise T ν)
    let g := tsvFilter (tsvAlphaStar (levels p) ν)
    Spectrum.window R (levels p) ν ∧
    (((∀ α, R g < R (jlsFilter α)) ∧ (∀ α, R g < R (taFilter α))) ↔
      1 / 3 < ν ∧ ν < 3) ∧
    (R g = R (Law.wienerFilter ν) ↔ ν = 1) ∧
    (ν = 1 →
      R g = 1 - 2 * ((T : ℝ) - 1) / (T : ℝ) ^ 2 ∧
      R (taFilter (taAlphaStar (levels p) ν)) = R (jlsFilter (jlsAlphaStar (levels p) ν))) := by
  let _ : IsProbabilityMeasure fair := fair_probability
  exact realized_window hT p fair (noise T ν) hν (centered T ν) (covariance T hν)

/-- A second fair coin selects one of two possible exceptional spectral indices. -/
def pivot (hT : 3 ≤ T) (θ : Bool) : Fin T :=
  if θ then ⟨0, by omega⟩ else ⟨1, by omega⟩

/-- The two outer atoms select distinct indices. -/
theorem pivot_ne (hT : 3 ≤ T) : pivot hT true ≠ pivot hT false := by
  intro h
  have he := congrArg Fin.val h
  simp [pivot] at he

/-- The conditional comparison and the free-gain optimum both hold for the same experiment. -/
theorem conditional (hT : 3 ≤ T) (hν : 0 < ν) :
    ∀ᵐ θ ∂fair,
      let p := pivot hT θ
      let R := Realization.loss p fair (noise T ν)
      Spectrum.window R (levels p) ν ∧
      ∀ g : ℝ → ℝ,
        R g = spectralRisk (levels p) ν g ∧
        R (Law.wienerFilter ν) ≤ R g ∧
        (R g = Law.wienerRisk (levels p) ν ↔
          ∀ i, g (levels p i) = Law.wienerFilter ν (levels p i)) := by
  let U := fun _ : Bool => (1 : Matrix (Fin T) (Fin T) ℝ)
  let V := fun θ => inputs (pivot hT θ)
  let Q := fun θ => frame (pivot hT θ)
  let L := fun θ => levels (pivot hT θ)
  let κ := fun _ : Bool => fair
  let E := fun _ : Bool => noise T ν
  have hlaw : ∀ᵐ θ ∂fair, IsProbabilityMeasure (κ θ) ∧ Law.HasMean (κ θ) (E θ) 0 ∧
      Law.HasMean (κ θ) (fun b => (E θ b)ᵀ * E θ b) (ν • (1 : Matrix (Fin T) (Fin T) ℝ)) :=
    Filter.Eventually.of_forall fun _ => ⟨fair_probability, centered T ν, covariance T hν⟩
  have hi := identity_orthogonal T
  have hw := Spectrum.conditional_window fair κ E U V U Q L hν
    (Filter.Eventually.of_forall fun θ =>
      ⟨hi, hi, (frame_orthogonal (pivot hT θ)).1, (frame_orthogonal (pivot hT θ)).2,
        inputs_svd (pivot hT θ), levels_pos hT (pivot hT θ), gram_regular hT (pivot hT θ)⟩) hlaw
  have hf := Law.conditional_weightRisk_wiener fair κ E U V U Q L (by omega) hν
    (Filter.Eventually.of_forall fun θ =>
      ⟨hi, hi, (frame_orthogonal (pivot hT θ)).1, (frame_orthogonal (pivot hT θ)).2,
        inputs_svd (pivot hT θ), levels_pos hT (pivot hT θ)⟩) hlaw
  exact hw.and hf

end

end WeightWitness

end

end Papers.other_polar_noise_window
