/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.BinarySignalColumns
public import Mathlib.Analysis.Fourier.ZMod

/-! Roots-of-unity phases, the signal states and the Fourier measurement of Appendix E. -/
public section
noncomputable section
open Matrix
open scoped BigOperators ComplexOrder
namespace Papers.arxiv_2611_30220.Cyclic
open Measurement Pinching

/-- The three cyclic labels. -/
abbrev Three := ZMod 3

/-- Coordinate j of the kth character uses the positive exponential exp(2πijk/3). -/
@[expose] def phase (j k : Three) : ℂ := ZMod.stdAddChar (j*k)

theorem phase_normalized (j k : Three) : ‖phase j k‖ = 1 := Circle.norm_coe _

private theorem star_char (a : Three) : star (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  simp only [ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv, Complex.star_def]
  exact (Circle.coe_inv_eq_conj _).symm

theorem phase_self (j k : Three) : phase j k * star (phase j k) = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, phase_normalized]
  norm_num

theorem phase_orthogonality (i j : Three) :
    ∑ k : Three, phase i k * star (phase j k) = if i = j then 3 else 0 := by
  simp only [phase, star_char, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← sub_mul]
  by_cases h : i=j
  · simp [h, ZMod.card]
  · simp only [h, ↓reduceIte]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar 3 (sub_ne_zero.mpr h))

private theorem real_star (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r

/-- The amplitudes after applying one cyclic phase shift. -/
@[expose] def wave (a : Three → ℝ) (k j : Three) : ℂ := (a j : ℂ) * phase j k

theorem wave_normalization (a : Three → ℝ) (k : Three) :
    amplitude (wave a k) (wave a k) = ((∑ j, (a j) ^ 2 : ℝ) : ℂ) := by
  simp only [amplitude, dotProduct, Pi.star_apply, wave, star_mul', real_star,
    Complex.ofReal_sum, Complex.ofReal_pow]
  apply Finset.sum_congr rfl
  intro j _
  linear_combination (a j : ℂ)^2 * phase_self j k

theorem wave_projector_sum (a : Three → ℝ) :
    ∑ k, projector (wave a k) = diagonal (fun j ↦ 3 * (a j : ℂ) ^ 2) := by
  ext i j
  simp only [Matrix.sum_apply, projector, vecMulVec_apply, Pi.star_apply, wave,
    star_mul', real_star]
  change (∑ k : Three, (a i : ℂ) * phase i k * ((a j : ℂ) * star (phase j k))) = _
  have eq (k : Three) : (a i : ℂ) * phase i k * ((a j : ℂ) * star (phase j k)) =
      ((a i : ℂ) * a j) * (phase i k * star (phase j k)) := by ring
  simp_rw [eq]
  rw [← Finset.mul_sum, phase_orthogonality]
  by_cases h : i=j
  · subst j
    simp only [↓reduceIte, diagonal_apply_eq]
    ring
  · simp [h]

/-- The uniform prior on the three labels. -/
@[expose] def prior (_ : Three) : ℝ := 1/3

theorem prior_nonneg (k : Three) : 0 ≤ prior k := by norm_num [prior]

theorem prior_sum : ∑ k, prior k = 1 := by norm_num [prior, ZMod.card]

/-- The cyclic signal with squared amplitudes given by the input spectrum. -/
@[expose] def signal (lam : Three → ℝ) (k : Three) := wave (fun j ↦ Real.sqrt (lam j)) k

theorem signal_normalized (lam : Three → ℝ) (hp : ∀ j, 0 ≤ lam j) (hs : ∑ j, lam j = 1)
    (k : Three) : amplitude (signal lam k) (signal lam k) = 1 := by
  simp only [signal, wave_normalization, Real.sq_sqrt (hp _), hs, Complex.ofReal_one]

/-- The pure density matrix of a normalized cyclic signal. -/
@[expose] def signalState (lam : Three →
  ℝ) (hp : ∀ j, 0 ≤ lam j) (hs : ∑ j, lam j = 1) (k : Three) :
    {M : Matrix Three Three ℂ // M.PosSemidef ∧ M.trace = 1} :=
  ⟨projector (signal lam k), projector_density _ (signal_normalized lam hp hs k)⟩

/-- The three prior-weighted pure signals in the cyclic ensemble. -/
@[expose] def signalBlocks₃ (lam : Three → ℝ) (hp : ∀ j, 0 ≤ lam j) (hs : ∑ j, lam j = 1) :=
  signalBlocks prior (fun k ↦ (signalState lam hp hs k).1)

/-- The normalized Fourier vector associated with a measurement outcome. -/
@[expose] def fourierVector (k : Three) := wave (fun _ ↦ (Real.sqrt 3)⁻¹) k

/-- The rank-one projector onto the corresponding Fourier vector. -/
@[expose] def fourierEffect (k : Three) : Matrix Three Three ℂ := projector (fourierVector k)

theorem fourier_povm : (∀ k, (fourierEffect k).PosSemidef) ∧ ∑ k, fourierEffect k = 1 := by
  refine ⟨fun k ↦ Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
  unfold fourierEffect fourierVector
  rw [wave_projector_sum, ← Matrix.diagonal_one]
  congr 1
  funext i
  norm_cast
  rw [inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

end Papers.arxiv_2611_30220.Cyclic
