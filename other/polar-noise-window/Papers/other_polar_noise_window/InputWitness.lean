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
The finite probability witness below instantiates the noisy-input experiment of Theorem 2.1.
-/

public import Papers.other_polar_noise_window.Realization
public import Mathlib.MeasureTheory.MeasurableSpace.Instances

/-!
# A finite witness for noisy inputs

A random sign and an independent uniform coordinate give a vector of squared
length ν with covariance (ν / T) I. Repeating this same vector in every column
shows that the input theorem allows perfect dependence between columns.
-/

namespace Papers.other_polar_noise_window

@[expose] public section

namespace InputWitness

open MeasureTheory Realization
noncomputable section

variable {T : ℕ} {ν : ℝ}

/-- The uniform law on the two signs and the T coordinate positions. -/
def law (T : ℕ) : Measure (Bool × Fin T) :=
  ENNReal.ofReal ((2 * (T : ℝ))⁻¹) • (∑ ω : Bool × Fin T, Measure.dirac ω)

/-- Every column equals the same signed coordinate vector of length √ν. -/
def noise (ν : ℝ) (ω : Bool × Fin T) : Matrix (Fin T) (Fin T) ℝ :=
  Matrix.of fun i _ => if ω.2 = i then (if ω.1 then Real.sqrt ν else -Real.sqrt ν) else 0

private theorem average (f : Bool × Fin T → ℝ) :
    Integrable f (law T) ∧
    (∫ ω, f ω ∂(law T)) =
      (2 * (T : ℝ))⁻¹ * ∑ k : Fin T, (f (true, k) + f (false, k)) := by
  have hf : ∀ ω ∈ (Finset.univ : Finset (Bool × Fin T)), Integrable f (Measure.dirac ω) :=
    fun _ _ => integrable_dirac (by simp)
  unfold law
  constructor
  · exact (integrable_finsetSum_measure.mpr hf).smul_measure ENNReal.ofReal_ne_top
  · rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
      integral_finsetSum_measure hf]
    simp only [integral_dirac, Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib]

/-- Every sign and coordinate pair has positive probability. -/
theorem atom_pos (ω : Bool × Fin T) : 0 < law T {ω} := by
  have ht : 0 < T := Nat.lt_of_le_of_lt (Nat.zero_le ω.2.val) ω.2.isLt
  have h : 0 < ENNReal.ofReal ((2 * (T : ℝ))⁻¹) := ENNReal.ofReal_pos.mpr (by positivity)
  rw [law, _root_.smul_apply, smul_eq_mul, _root_.sum_apply]
  simp only [Measure.dirac_apply, Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply]
  simpa using h

/-- The nonempty sample space has total mass one. -/
theorem law_probability (ht : 0 < T) : IsProbabilityMeasure (law T) := by
  apply isProbabilityMeasure_iff_real.mpr
  have h := (average (T := T) fun _ => (1 : ℝ)).2
  rw [integral_const, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h
  rw [h, show (T : ℝ) * (1 + 1) = 2 * (T : ℝ) by ring]
  exact inv_mul_cancel₀ (by positivity)

/-- The perturbation is nonzero at every point of the sample space. -/
theorem noise_ne_zero (hν : 0 < ν) (ω : Bool × Fin T) : noise ν ω ≠ 0 := by
  intro h
  have he := congrArg (fun A : Matrix (Fin T) (Fin T) ℝ => A ω.2 ω.2) h
  have hp := (Real.sqrt_pos.mpr hν).ne'
  cases ω with
  | mk s k => cases s <;> simp [noise, hp] at he

/-- The two signs cancel separately at each coordinate. -/
theorem centered (T : ℕ) (ν : ℝ) : Law.HasMean (law T) (noise ν) 0 := by
  intro a j
  obtain ⟨hi, he⟩ := average (fun ω : Bool × Fin T => noise ν ω a j)
  have hz (k : Fin T) : noise ν (true, k) a j + noise ν (false, k) a j = 0 := by
    by_cases h : k = a <;> simp [noise, h]
  refine ⟨hi, ?_⟩
  rw [he]
  simp [hz]

/-- The product entries are integrable and give exactly the stipulated
second moment in each column. -/
theorem column_covariance (hν : 0 < ν) (j a b : Fin T) :
    Integrable (fun ω => noise ν ω a j * noise ν ω b j) (law T) ∧
    (∫ ω, noise ν ω a j * noise ν ω b j ∂(law T)) =
      (ν / (T : ℝ)) * (1 : Matrix (Fin T) (Fin T) ℝ) a b := by
  obtain ⟨hi, he⟩ := average (fun ω : Bool × Fin T => noise ν ω a j * noise ν ω b j)
  have hp (k : Fin T) :
      noise ν (true, k) a j * noise ν (true, k) b j +
        noise ν (false, k) a j * noise ν (false, k) b j =
      if k = a then 2 * ν * (1 : Matrix (Fin T) (Fin T) ℝ) a b else 0 := by
    by_cases h : k = a
    · subst k
      by_cases hab : a = b
      · subst b
        simp [noise, Real.mul_self_sqrt hν.le, two_mul]
      · simp [noise, hab]
    · simp [noise, h]
  refine ⟨hi, ?_⟩
  have ht : 0 < T := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  rw [he]
  simp_rw [hp]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  field_simp

/-- The sharp design satisfies the noisy-input window theorem for every
positive noise level, without supplying any assumptions on a noise law. -/
theorem realized_input_window (hT : 3 ≤ T) (p : Fin T) (hν : 0 < ν) :
    Spectrum.window (Law.inputRisk (law T) (noise ν)
      (1 : Matrix (Fin T) (Fin T) ℝ) (inputs p) 1 (levels p)) (levels p) ν := by
  have ht : 0 < T := Nat.lt_of_le_of_lt (Nat.zero_le p.val) p.isLt
  let : IsProbabilityMeasure (law T) := law_probability ht
  obtain ⟨hQ, hQ'⟩ := frame_orthogonal p
  obtain ⟨htr, hne⟩ := gram_regular hT p
  have hI := identity_orthogonal T
  exact Spectrum.input_window (law T) (noise ν) (1 : Matrix (Fin T) (Fin T) ℝ)
    (inputs p) 1 (frame p) (levels p) ν
    hI hI hQ hQ' (inputs_svd p) (levels_pos hT p) htr hne hν (centered T ν)
    (column_covariance hν)

end
end InputWitness

end

end Papers.other_polar_noise_window
