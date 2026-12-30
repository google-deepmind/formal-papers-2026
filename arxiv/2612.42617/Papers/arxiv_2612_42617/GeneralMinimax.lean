/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Hien Dang, Pratik Patil, and Alessandro Rinaldo, High-Dimensional Prediction with Covariate
Measurement Error: Minimax Rates and Spectral Instance Optimality (2026).
https://arxiv.org/abs/2612.42617v1 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Adapted from the authors' Lean companion at https://pratikpatil.io/lean/measurement-error/.
-/

public import Papers.arxiv_2612_42617.RotationMinimax
public import Papers.arxiv_2612_42617.FixedSignMinimax

/-! # The general minimax lower bound over oriented source balls -/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal NNReal

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- Source and variance contributions at a single positive spectral threshold. -/
noncomputable def structuredRateAt (n : ℕ) (d : Fin p → ℝ) (c σ₀sq : ℝ≥0)
    (ν R t : ℝ) : ℝ :=
  min (R ^ 2 * t ^ (ν + 1) / (t + c))
    ((σ₀sq : ℝ) * ((Finset.univ.filter fun j => t ≤ d j).card : ℝ) / n)

/-- Balance source membership against the binary testing budget. The factor
sixteen in the variance budget gives a factor 3/128 after averaging sign errors. -/
private theorem exists_signAmplitude {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {B v : ℝ} (hB : 0 ≤ B) (hv : 0 ≤ v) :
    ∃ h : ℝ, 0 ≤ h ∧ h ^ 2 ≤ B / m ∧ h ^ 2 ≤ v / (16 * n) ∧
      3 / 128 * min B (v * m / n) ≤ 3 / 8 * m * h ^ 2 := by
  let a := min (B / m) (v / (16 * n))
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have ha : 0 ≤ a := le_min (by positivity) (by positivity)
  refine ⟨Real.sqrt a, Real.sqrt_nonneg _, ?_⟩
  rw [Real.sq_sqrt ha]
  refine ⟨min_le_left _ _, min_le_right _ _, ?_⟩
  have hbound : min B (v * m / n) ≤ (16 * m) * a := by
    dsimp [a]
    rw [mul_min_of_nonneg _ _ (by positivity)]
    apply le_min
    · calc
        _ ≤ B := min_le_left _ _
        _ ≤ (16 * m) * (B / m) := by
          field_simp
          nlinarith [mul_nonneg hm'.le hB]
    · calc
        _ ≤ v * m / n := min_le_right _ _
        _ = _ := by field_simp
  linarith [show 3 / 8 * (m : ℝ) * a = (3 / 128) * (16 * m * a) by ring]

/-- A single bound on the risk controls half the sum of two lower bounds,
including when a supremum is infinite. -/
private theorem half_mul_add_le {b x y L : ℝ≥0∞} (hx : b * x ≤ L) (hy : b * y ≤ L) :
    ENNReal.ofReal (1 / 2) * b * (x + y) ≤ L := by
  calc
    _ = ENNReal.ofReal (1 / 2) * (b * x + b * y) := by ring
    _ ≤ ENNReal.ofReal (1 / 2) * (L + L) :=
      mul_le_mul_right (add_le_add hx hy) _
    _ = L := by
      rw [← two_mul, ← mul_assoc]
      have hh : ENNReal.ofReal (1 / 2) * 2 = 1 := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        norm_num
      rw [hh, one_mul]

/-- The sum of both spectral lower bounds for a common spectrum, followed
by the supremum over allowed spectra. An empty index set contributes zero. -/
noncomputable def generalLowerRate (n : ℕ) (spectra : Set (Fin p → ℝ))
    (ν R : ℝ) (c σ₀sq : ℝ≥0) : ℝ≥0∞ :=
  ⨆ d ∈ spectra, (⨆ (t : ℝ) (_ : 0 < t), ENNReal.ofReal (structuredRateAt n d c σ₀sq ν R t)) +
    ⨆ (k : Fin p) (_ : 0 < d k), ENNReal.ofReal (rotationRate n d c k ν R)

/-- A uniform bound on a fixed rule over the diagonal Gaussian submodel
already has to pay the structured rate. -/
theorem structuredRateAt_le_of_gaussianRisk {d : Fin p → ℝ}
    (hd : ∀ j, 0 ≤ d j) {c σ₀sq : ℝ≥0} {ν R t : ℝ}
    (hn : 0 < n) (hσ : 0 < σ₀sq) (hν : 1 ≤ ν) (hR : 0 ≤ R) (ht : 0 < t)
    {fit : ObservedTraining n p → Feature p} (hfit : Measurable fit)
    {L : ℝ≥0∞} (hL : ∀ w : Feature p, ‖w‖ ≤ R →
      modelLearningRisk (observedTrainingLaw (gaussianLatentLaw n (diagonal d) c σ₀sq)
        (diagonalSource d ν w)) (diagonal d) c (diagonalSource d ν w) fit ≤ L) :
    ENNReal.ofReal (3/128 * structuredRateAt n d c σ₀sq ν R t) ≤ L := by
  classical
  let T := Finset.univ.filter (fun j => t ≤ d j)
  let B := R^2 * t^(ν+1) / (t+c)
  have hpow : 0 < t^(ν+1) := Real.rpow_pos_of_pos ht _
  have hden : 0 < t + (c : ℝ) := by positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  change ENNReal.ofReal (3/128 * min B ((σ₀sq : ℝ) * (T.card : ℝ) / n)) ≤ _
  by_cases he : T.card = 0
  · simp [he, min_eq_right hB]
  have hm : 0 < T.card := Nat.pos_of_ne_zero he
  have hm' : 0 < (T.card : ℝ) := by exact_mod_cast hm
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hσ' : 0 < (σ₀sq : ℝ) := hσ
  obtain ⟨h, hh, hs, hv, hrate⟩ := exists_signAmplitude hm hn hB hσ'.le
  apply (ENNReal.ofReal_le_ofReal hrate).trans
  refine signAmplitude_le_of_gaussianRisk hd c hσ T ht
    (fun j hj => (Finset.mem_filter.mp hj).2) hν hR hh ?_ ?_ hfit hL
  · have h1 := (le_div_iff₀ hm').mp hs
    have h2 := (le_div_iff₀ hden).mp h1
    apply (div_le_iff₀ hpow).mpr
    linarith only [h2, show (T.card : ℝ) * h^2 * (t + c) = h^2 * T.card * (t + c) by ring]
  · have h1 := (le_div_iff₀ (show 0 < 16 * (n : ℝ) by positivity)).mp hv
    apply (div_le_iff₀ hσ').mpr
    linarith only [h1, show 2 * (n : ℝ) * h^2 = h^2 * (16 * n) / 8 by ring]

/-- The source–capacity rate at every positive threshold, including when
the active set is empty or the measurement variance vanishes. -/
theorem structuredRateAt_le_minimaxLearningRisk {spectra : Set (Fin p → ℝ)} {d : Fin p → ℝ}
    (hdmem : d ∈ spectra) (hd : ∀ j, 0 ≤ d j) {c σ₀sq : ℝ≥0} {ν R t : ℝ}
    (hn : 0 < n) (hσ : 0 < σ₀sq) (hν : 1 ≤ ν) (hR : 0 ≤ R) (ht : 0 < t) :
    ENNReal.ofReal (3/128 * structuredRateAt n d c σ₀sq ν R t) ≤
      minimaxLearningRisk n spectra ν R c σ₀sq := by
  apply le_minimaxLearningRisk
  intro fit hfit
  apply structuredRateAt_le_of_gaussianRisk hd hn hσ hν hR ht hfit
  intro w hw
  exact modelLearningRisk_le_worstLearningRisk (diagonal_inOrientedSourceBall hdmem hd ν w hw)
    (gaussianLatentLaw_admissible n _ c σ₀sq) fit

/-- Explicit uniform constant for the sum of the structured and rotation rates. -/
theorem generalLowerRate_le_minimaxLearningRisk {spectra : Set (Fin p → ℝ)}
    {ν R dMax cMax : ℝ} {c σ₀sq : ℝ≥0} (hn : 0 < n) (hν : 1 ≤ ν) (hR : 0 ≤ R)
    (hσ : 0 < σ₀sq) (hdMax : 0 ≤ dMax) (hc : (c : ℝ) ≤ cMax)
    (hspectra : ∀ d ∈ spectra, ∀ j, 0 ≤ d j ∧ d j ≤ dMax) :
    ENNReal.ofReal (rotationFraction (rotationKLConstant ν R cMax dMax σ₀sq) / 256) *
      generalLowerRate n spectra ν R c σ₀sq ≤ minimaxLearningRisk n spectra ν R c σ₀sq := by
  let ε := rotationFraction (rotationKLConstant ν R cMax dMax σ₀sq)
  have hcMax : 0 ≤ cMax := c.coe_nonneg.trans hc
  have hK : 0 < rotationKLConstant ν R cMax dMax σ₀sq := by
    unfold rotationKLConstant
    positivity
  obtain ⟨hε, hε1, _, _⟩ := rotationFraction_bounds hK
  change 0 < ε at hε
  change ε ≤ 1 at hε1
  have hscale : ENNReal.ofReal (ε / 256) =
      ENNReal.ofReal (1/2) * ENNReal.ofReal (ε/128) := by
    rw [← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  change ENNReal.ofReal (ε/256) * _ ≤ _
  rw [hscale, generalLowerRate, ENNReal.mul_iSup]
  refine iSup_le fun d => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hd => half_mul_add_le ?_ ?_
  · simp only [ENNReal.mul_iSup, iSup_le_iff]
    intro t ht
    have hscale' : ENNReal.ofReal (ε/128) ≤ ENNReal.ofReal (3/128) :=
      ENNReal.ofReal_le_ofReal (by linarith)
    calc
      _ ≤ ENNReal.ofReal (3/128) * ENNReal.ofReal (structuredRateAt n d c σ₀sq ν R t) :=
        mul_le_mul_left hscale' _
      _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by norm_num)]
        exact structuredRateAt_le_minimaxLearningRisk hd (fun j => (hspectra d hd j).1)
          hn hσ hν hR ht
  · simp only [ENNReal.mul_iSup, iSup_le_iff]
    intro k hk
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact rotationRate_le_minimaxLearningRisk hd (fun j => (hspectra d hd j).1)
      hn k hk hσ hν hR hc (hspectra d hd k).2

/-- The general minimax lower-bound principle. The positive constant is
chosen before the dimensions, the covariance class, and the measurement variance. -/
theorem general_minimax_lower_bound (ν R dMax cMax : ℝ) (σ₀sq : ℝ≥0)
    (hν : 1 ≤ ν) (hR : 0 ≤ R) (hdMax : 0 ≤ dMax) (hcMax : 0 ≤ cMax) (hσ : 0 < σ₀sq) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n p : ℕ), 0 < n → ∀ (spectra : Set (Fin p → ℝ)),
      (∀ d ∈ spectra, ∀ j, 0 ≤ d j ∧ d j ≤ dMax) → ∀ c : ℝ≥0, (c : ℝ) ≤ cMax →
      ENNReal.ofReal C * generalLowerRate n spectra ν R c σ₀sq ≤
        minimaxLearningRisk n spectra ν R c σ₀sq := by
  have hK : 0 < rotationKLConstant ν R cMax dMax σ₀sq := by
    unfold rotationKLConstant
    positivity
  refine ⟨rotationFraction (rotationKLConstant ν R cMax dMax σ₀sq) / 256,
    div_pos (rotationFraction_bounds hK).1 (by norm_num), ?_⟩
  intro n p hn spectra hspectra c hc
  exact generalLowerRate_le_minimaxLearningRisk hn hν hR hσ hdMax hc hspectra

/-- Specialization to the manuscript's class of all nonzero positive semidefinite
covariances with largest eigenvalue at most dMax, represented by sorted spectra. -/
theorem boundedSpectra_minimax_lower_bound (ν R dMax cMax : ℝ) (σ₀sq : ℝ≥0)
    (hν : 1 ≤ ν) (hR : 0 ≤ R) (hdMax : 0 ≤ dMax) (hcMax : 0 ≤ cMax) (hσ : 0 < σ₀sq) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n p : ℕ), 0 < n → ∀ c : ℝ≥0, (c : ℝ) ≤ cMax →
      ENNReal.ofReal C * generalLowerRate n (boundedSpectra p dMax) ν R c σ₀sq ≤
        minimaxLearningRisk n (boundedSpectra p dMax) ν R c σ₀sq := by
  obtain ⟨C, hC, h⟩ := general_minimax_lower_bound ν R dMax cMax σ₀sq hν hR hdMax hcMax hσ
  exact ⟨C, hC, fun n p hn c hc => h n p hn (boundedSpectra p dMax)
    (fun _ hd => hd.2.1) c hc⟩

end Papers.arxiv_2612_42617
