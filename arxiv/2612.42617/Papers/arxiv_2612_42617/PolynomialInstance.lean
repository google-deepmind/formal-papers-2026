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

public import Papers.arxiv_2612_42617.PolynomialInstanceFunctional
public import Papers.arxiv_2612_42617.PolynomialInstanceBridge
import Mathlib.NumberTheory.Harmonic.Bounds

/-! # Spectral instance optimality with a polynomial clean spectrum -/

@[expose] public section

open Filter Matrix MeasureTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2612_42617

/-- For a fixed signal with the two-sided source profile, the spectral oracle and
thresholded iterated Tikhonov at the instance crossover attain the clean rate
plus the three-branch noise profile, including its critical logarithm. -/
theorem polynomial_spectralInstance_learning_rate (k : ℕ) (M σsq : ℝ≥0)
    {a L U φ lo hi ℓ H B ν b : ℝ} (ha : 1 < a) (hL : 0 < L) (hLU : L ≤ U)
    (hφ : 0 < φ) (hlohi : lo < hi) (hlo : (1 - Real.sqrt φ) ^ 2 < lo)
    (hhi : hi < (1 + Real.sqrt φ) ^ 2) (hℓ : 0 < ℓ) (hH : 0 ≤ H)
    (hσ : 0 < σsq) (hν : 1 < ν) (hq : ν < (2 * (k + 1) : ℕ)) (hb : 2 * (2 + Real.sqrt φ) ^ 2 < b) :
    ∃ A₀ : ℝ, 2 ≤ A₀ ∧ ∀ A ≥ A₀, ∃ K₁ : ℝ, 0 < K₁ ∧ ∃ K₂ : ℝ, 0 < K₂ ∧
      ∀ {p : ℕ → ℕ} (d : (n : ℕ) → Fin (p n) → ℝ)
        (θ : (n : ℕ) → Feature (p n)) (c : ℕ → ℝ≥0),
      Tendsto (fun n : ℕ => (p n : ℝ)/n) atTop (𝓝 φ) →
      Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0) →
      (∀ᶠ n in atTop, HasPolynomialSpectrum (d n) a L U) →
      (∀ᶠ n in atTop, TwoSidedInstanceSource (d n) (θ n) ν ℓ H B) →
      ∀ᶠ n in atTop, ∀ V : Covariance (p n), V*Vᵀ = 1 →
        ∀ μ : Measure (LatentTraining n (p n)), AdmissibleTraining μ
          (V*diagonal (d n)*Vᵀ) (c n) σsq →
          let θ' := rotateFeature V (θ n)
          let f := thresholdTikhonov (k+1)
            (A*max (cleanCrossoverScale n {d n} 1 ν σsq) (c n : ℝ)) (b*c n)
          let rate := (n:ℝ)^(-(a*ν/(a*ν+1))) + polynomialInstanceNoiseProfile ν (c n)
          let oracle := instanceSpectralRisk μ (V*diagonal (d n)*Vᵀ) θ' (c n) M lo hi
          let risk := modelLearningRisk (observedTrainingLaw μ θ') (V*diagonal (d n)*Vᵀ)
            (c n) θ' (spectralEstimator f)
          f ∈ locallyRegularSpectralClass lo hi M (c n) ∧
            ENNReal.ofReal (K₁*rate) ≤ oracle ∧ oracle ≤ risk ∧
              risk ≤ ENNReal.ofReal (K₂*rate) := by
  obtain ⟨v,V,hv,hV,hfun⟩ := polynomial_instance_learning_functional σsq ha hν hL hLU hφ hσ
  obtain ⟨A₀,hA₀,hgen⟩ := polynomial_spectralInstance_at_crossover (B:=B) k M σsq ha hL hLU hφ
    hlohi hlo hhi hℓ hH hσ hν hq hb
  refine ⟨A₀,hA₀,?_⟩
  intro A hA
  obtain ⟨m,hm,u,hu,hr⟩ := hgen A hA
  refine ⟨m*v,mul_pos hm hv,u*V,mul_pos hu hV,?_⟩
  intro p d θ c hdim hc hd hs
  filter_upwards [hr d θ c hdim hc hd hs, hfun d c hdim hc hd] with n h hscale
  intro Q hQ μ hμ
  have hrn := h Q hQ μ hμ
  dsimp only at hrn hscale ⊢
  refine ⟨hrn.1, (ENNReal.ofReal_le_ofReal ?_).trans hrn.2.1, hrn.2.2.1,
    hrn.2.2.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hscale.1 hm.le
  · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hscale.2 hu.le

/-- At ν = 1 the coordinate lower bound alone forces logarithmic growth
of the squared signal norm, precluding a uniform bound as p tends to infinity. -/
theorem polynomial_endpoint_signal_norm {a L U ℓ : ℝ} (ha : 0 < a)
    (hL : 0 < L) (hLU : L ≤ U) (hℓ : 0 < ℓ) :
    ∃ k : ℝ, 0 < k ∧ ∀ {p : ℕ} (d : Fin p → ℝ) (θ : Feature p),
      HasPolynomialSpectrum d a L U →
      (∀ i, ℓ*d i/eigenvalueCountAt d (d i) ≤ d i*(θ i)^2) →
      k*Real.log ((p+1:ℕ):ℝ) ≤ ‖θ‖^2 := by
  obtain ⟨l,u,hl,hu,hcount⟩ := polynomial_count_at_eigenvalue_bounds ha hL hLU
  refine ⟨ℓ/u,div_pos hℓ hu,?_⟩
  intro p d θ hd hs
  let w := fun j : ℕ => (((j+1:ℕ):ℝ))⁻¹
  have hcoord (i : Fin p) : (ℓ/u)*w i.val ≤ (θ i)^2 := by
    let j : ℝ := ((i.val+1:ℕ):ℝ)
    have hj : 0 < j := by dsimp [j]; positivity
    have hi : 0 < d i := (mul_pos hL (Real.rpow_pos_of_pos hj _)).trans_le (hd i).1
    have hc := hcount d hd i
    have hF := (mul_pos hl hj).trans_le hc.1
    have hθ : ℓ/(eigenvalueCountAt d (d i):ℝ) ≤ (θ i)^2 := by
      apply le_of_mul_le_mul_left (a:=d i) _ hi
      convert hs i using 1
      ring
    calc (ℓ/u)*w i.val = ℓ/(u*j) := by dsimp [w,j]; ring
         _ ≤ _ := (div_le_div_of_nonneg_left hℓ.le hF hc.2).trans hθ
  have hh : Real.log ((p+1:ℕ):ℝ) ≤ ∑ j ∈ Finset.range p, w j := by
    simpa only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
      w] using log_add_one_le_harmonic p
  calc _ ≤ (ℓ/u)*∑ j ∈ Finset.range p, w j := mul_le_mul_of_nonneg_left hh (div_nonneg hℓ.le hu.le)
       _ = ∑ i : Fin p, (ℓ/u)*w i.val := by rw [← Fin.sum_univ_eq_sum_range w, Finset.mul_sum]
       _ ≤ ∑ i, (θ i)^2 := Finset.sum_le_sum fun i _ => hcoord i
       _ = ‖θ‖^2 := (EuclideanSpace.real_norm_sq_eq θ).symm

/-- A polynomial two-sided lower source profile requires growing radius at its
own smoothness. At ν = 1 the source variable equals the signal itself. -/
theorem polynomial_twoSided_source_radius_lower {a L U ℓ ν : ℝ} (ha : 0 < a)
    (hL : 0 < L) (hLU : L ≤ U) (hℓ : 0 < ℓ) :
    ∃ k : ℝ, 0 < k ∧ ∀ {p : ℕ} (d : Fin p → ℝ) (w : Feature p),
      HasPolynomialSpectrum d a L U →
      (∀ i, ℓ*(d i)^ν/eigenvalueCountAt d (d i) ≤ d i*(diagonalSource d ν w i)^2) →
      k*Real.log ((p+1:ℕ):ℝ) ≤ ‖w‖^2 := by
  obtain ⟨k,hk,hbound⟩ := polynomial_endpoint_signal_norm ha hL hLU hℓ
  refine ⟨k,hk,?_⟩
  intro p d w hd hs
  apply hbound d w hd
  intro i
  have hi : 0 < d i := (mul_pos hL (Real.rpow_pos_of_pos (by positivity) _)).trans_le (hd i).1
  have hsq : (diagonalSource d ν w i)^2 = d i^(ν-1)*(w i)^2 := by
    simp only [diagonalSource, WithLp.ofLp_toLp, mul_pow]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hi.le]; norm_num
  have hpow : d i*d i^(ν-1) = d i^ν := by
    rw [mul_comm, ← Real.rpow_add_one hi.ne', sub_add_cancel]
  have he := hs i
  rw [hsq, ← mul_assoc, hpow] at he
  have hcoef : ℓ/(eigenvalueCountAt d (d i):ℝ) ≤ (w i)^2 := by
    apply le_of_mul_le_mul_left (a:=d i^ν) _ (Real.rpow_pos_of_pos hi _)
    convert he using 1
    ring
  calc _ = d i*(ℓ/(eigenvalueCountAt d (d i):ℝ)) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left hcoef hi.le

end Papers.arxiv_2612_42617
