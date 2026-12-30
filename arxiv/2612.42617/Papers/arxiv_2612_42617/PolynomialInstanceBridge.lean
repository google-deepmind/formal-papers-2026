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

public import Papers.arxiv_2612_42617.PolynomialInstanceConditions
public import Papers.arxiv_2612_42617.PolynomialInstanceSumCount
public import Papers.arxiv_2612_42617.PolynomialStructured
import Mathlib.Analysis.PSeries

/-! # Uniform signal norm and clean-oracle excess for a polynomial instance -/

@[expose] public section

open Filter Matrix MeasureTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2612_42617

/-- The upper coordinate source inequalities alone imply a norm bound uniform
in the dimension for every positive polynomial spectrum at smoothness ν > 1. -/
theorem polynomial_source_coordinate_norm_bound {a L U ν H : ℝ} (ha : 0 < a)
    (hL : 0 < L) (hLU : L ≤ U) (hν : 1 < ν) (hH : 0 ≤ H) :
    ∃ B : ℝ, ∀ {p : ℕ} (d : Fin p → ℝ) (θ : Feature p), HasPolynomialSpectrum d a L U →
      (∀ i, d i*(θ i)^2 ≤ H*d i^ν/eigenvalueCountAt d (d i)) → ‖θ‖ < B := by
  obtain ⟨l,_,hl,_,hcount⟩ := polynomial_count_at_eigenvalue_bounds ha hL hLU
  let e := -a*(ν-1)-1
  let w (j : ℕ) := ((j+1:ℕ):ℝ)^e
  let K := H*U^(ν-1)/l
  have hU := hL.trans_le hLU
  have he : e < -1 := by dsimp [e]; nlinarith [mul_pos ha (sub_pos.mpr hν)]
  have hsum : Summable w := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr he)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨Real.sqrt (K* ∑' j, w j)+1,?_⟩
  intro p d θ hd hs
  have hterms (i : Fin p) : (θ i)^2 ≤ K*w i.val := by
    let j : ℝ := (i.val+1:ℕ)
    have hj : 0 < j := by dsimp [j]; positivity
    have hdi : 0 < d i := (mul_pos hL (Real.rpow_pos_of_pos hj _)).trans_le (hd i).1
    have hF := (hcount d hd i).1
    have hE := hs i
    rw [show ν = (ν-1)+1 by ring] at hE
    rw [Real.rpow_add_one hdi.ne'] at hE
    have hpart : (θ i)^2 ≤ H*d i^(ν-1)/(eigenvalueCountAt d (d i):ℝ) := by
      apply le_of_mul_le_mul_left (a:=d i) _ hdi
      convert hE using 1
      ring_nf
    calc
      _ ≤ _ := hpart
      _ ≤ H*(U*j^(-a))^(ν-1)/(l*j) := by
        apply div_le_div₀ (by positivity) _ (mul_pos hl hj) hF
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hdi.le
          (hd i).2 (sub_nonneg.mpr hν.le)) hH
      _ = K*w i.val := by
        change _ = (H*U^(ν-1)/l)*j^(-a*(ν-1)-1)
        rw [Real.mul_rpow hU.le (Real.rpow_nonneg hj.le _), ← Real.rpow_mul hj.le,
          Real.rpow_sub_one hj.ne']
        ring
  have hnorm : ‖θ‖^2 ≤ K* ∑' j, w j := calc
    _ = ∑ i, (θ i)^2 := (EuclideanSpace.real_norm_sq_eq θ)
    _ ≤ ∑ i, K*w i.val := Finset.sum_le_sum fun i _ => hterms i
    _ = K*∑ j ∈ Finset.range p, w j := by rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range w]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ (fun j _ => by dsimp [w]; positivity)) hK
  exact lt_of_le_of_lt (Real.le_sqrt_of_sq_le hnorm) (by linarith)

private theorem lower_clean_instance {x c S P g C K Δ : ℝ} (hy : 0 ≤ x) (hc : 0 ≤ c)
    (hS : 0 ≤ S) (hP : 0 ≤ P) (hg : 0 < g) (hC : 0 < C) (hK : 0 < K)
    (hsplit : x ≤ C * S ∨ x ≤ c) (hgap : g * c ≤ Δ) :
    min (K/C) (g/2)*(x+c) ≤ Δ+K*(S+P) := by
  let m := min (K/C) (g/2)
  have hm : 0 ≤ m := le_min (div_nonneg hK.le hC.le) (by positivity)
  have hmc : m*c ≤ g*c := mul_le_mul_of_nonneg_right ((min_le_right
    ..).trans (half_le_self hg.le)) hc
  have hr : 0 ≤ K*(S+P) := mul_nonneg hK.le (add_nonneg hS hP)
  rcases hsplit with h | h
  · have hmx : m*x ≤ K*(S+P) := calc
      _ ≤ K/C*(C*S) := mul_le_mul (min_le_left ..) h hy (div_nonneg hK.le hC.le)
      _ = K*S := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hP) hK.le
    change m*(x+c) ≤ _
    rw [mul_add, add_comm (m*x)]
    exact add_le_add (hmc.trans hgap) hmx
  · calc
      _ ≤ (g/2)*(c+c) := mul_le_mul (min_le_right ..) (add_le_add h le_rfl)
        (add_nonneg hy hc) (by positivity)
      _ = g*c := by ring
      _ ≤ _ := hgap.trans (le_add_of_nonneg_right hr)

/-- The infimum over locally regular spectral filters at a fixed polynomial
signal and the estimator at the actual crossover both attain the same
rate above the clean oracle. The irreducible gap suffices to cover all measurement contributions. -/
theorem polynomial_spectralInstance_cleanExcess_at_crossover (k : ℕ) (M σsq : ℝ≥0)
    {a L U φ lo hi ℓ H B ν b : ℝ} (ha : 1 < a) (hL : 0 < L) (hLU : L ≤ U)
    (hφ : 0 < φ) (hlohi : lo < hi) (hlo : (1 - Real.sqrt φ) ^ 2 < lo)
    (hhi : hi < (1 + Real.sqrt φ) ^ 2) (hℓ : 0 < ℓ) (hH : 0 ≤ H)
    (hσ : 0 < σsq) (hν : 1 < ν) (hq : ν < (2 * (k + 1) : ℕ)) (hb : 2 * (2 + Real.sqrt φ) ^ 2 < b) :
    ∃ A₀ : ℝ, 2 ≤ A₀ ∧ ∀ A ≥ A₀, ∃ m : ℝ, 0 < m ∧ ∃ u : ℝ, 0 < u ∧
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
          let rate := (n:ℝ)^(-(a*ν/(a*ν+1))) + (c n : ℝ)
          let oracle := instanceSpectralRisk μ (V*diagonal (d n)*Vᵀ) θ' (c n) M lo hi
          let risk := modelLearningRisk (observedTrainingLaw μ θ') (V*diagonal (d n)*Vᵀ)
            (c n) θ' (spectralEstimator f)
          let Δ := ENNReal.ofReal (measurementLoss (V*diagonal (d n)*Vᵀ) (c n) θ')
          ENNReal.ofReal (m*rate) ≤ Δ+oracle ∧ Δ+oracle ≤ Δ+risk ∧
            Δ+risk ≤ ENNReal.ofReal (u*rate) := by
  obtain ⟨A₀,hA₀,hgen⟩ := polynomial_spectralInstance_at_crossover (B:=B)
    k M σsq ha hL hLU hφ hlohi hlo hhi hℓ hH hσ hν hq hb
  refine ⟨A₀,hA₀,?_⟩
  intro A hA
  obtain ⟨K,hK,J,hJ,hmain⟩ := hgen A hA
  let e := a/(a*ν+1)
  let l := ((σsq:ℝ)*L^a⁻¹/(2*(1:ℝ)^2))^e
  let u := ((σsq:ℝ)*U^a⁻¹/(1:ℝ)^2)^e
  let C := 2*(2:ℝ)^(ν+1)
  let g := ℓ*L^ν/(U/L)^a⁻¹/(U+1)
  let m := min (K/C) (g/2)
  let v := (2*u)^ν
  have hU := hL.trans_le hLU
  have ha₀ := zero_lt_one.trans ha
  have hν₀ := zero_lt_one.trans hν
  have hσ' : 0 < (σsq:ℝ) := hσ
  have hl : 0 < l := by dsimp [l]; positivity
  have hu : 0 < u := by dsimp [u]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hg : 0 < g := by dsimp [g]; positivity
  have hm : 0 < m := lt_min (div_pos hK hC) (half_pos hg)
  have hv : 0 < v := by dsimp [v]; positivity
  let up := max (J*v) (B^2+J*(B^2/ℓ))
  have hup : 0 < up := lt_max_of_lt_left (mul_pos hJ hv)
  refine ⟨m*min (l^ν) 1, mul_pos hm (lt_min (Real.rpow_pos_of_pos hl _) one_pos), up, hup, ?_⟩
  intro p d θ c haspect hc hspec hs
  have hdim := haspect.eventually_const_le (half_lt_self hφ)
  have hcross := polynomial_crossover_eventually (R:=1) (ν:=ν) (σ:=(σsq:ℝ)) ha₀ hL hU
    zero_lt_one hν₀ hσ' (half_pos hφ) hdim
  filter_upwards [hmain d θ c haspect hc hspec hs, hcross, hspec, hs, hdim,
    hc.eventually_le_const zero_lt_one, eventually_gt_atTop (0:ℕ)] with n hr ht hd hsn hpn hcn hn
  let t := cleanCrossoverScale n {d n} 1 ν σsq
  let X := (n:ℝ)^(-(a*ν/(a*ν+1)))
  let S := classStructuredRate n {d n} (c n) σsq ν 1
  let P := instancePerturbationSpectrum (d n) ν (c n)
  have htband := ht {d n} (Set.singleton_nonempty _) (by simpa using hd)
  have hn' := (Nat.cast_pos (α:=ℝ)).mpr hn
  have htpos : 0 < t := (mul_pos hl (Real.rpow_pos_of_pos hn' _)).trans_le htband.1
  have hx : 0 ≤ X := Real.rpow_nonneg hn'.le _
  have heq (z : ℝ) (hz : 0 ≤ z) : (z*(n:ℝ)^(-e))^ν = z^ν*X := by
    rw [Real.mul_rpow hz (Real.rpow_nonneg hn'.le _), ← Real.rpow_mul hn'.le]
    dsimp [X,e]
    congr 2
    ring
  have hxl : l^ν*X ≤ t^ν := (heq l hl.le).symm.trans_le
    (Real.rpow_le_rpow (mul_nonneg hl.le (Real.rpow_nonneg hn'.le _)) htband.1 hν₀.le)
  have hxu : (2*t)^ν ≤ v*X := calc
    _ ≤ (2*(u*(n:ℝ)^(-e)))^ν := by gcongr; exact htband.2.1
    _ = v*X := by rw [← mul_assoc, heq _ (by positivity)]
  have hd₀ (i) : 0 ≤ d n i := (show 0 ≤ L*((i.val+1:ℕ):ℝ)^(-a) by positivity).trans (hd i).1
  have hp : 0 < p n := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hpn
    linarith
  have hS : 0 ≤ S := classStructuredRate_nonneg (Set.singleton_nonempty _) _ _ _ _
  have hP : 0 ≤ P := Finset.sum_nonneg (fun i _ => by positivity [hd₀ i])
  have hsbound := structuredRate_crossover_bounds (R:=1) (c n) σsq
    (Set.singleton_nonempty _) hν₀.le hσ htpos rfl
  simp only [one_pow,one_mul] at hsbound
  have hsplit : t^ν ≤ C*S ∨ t^ν ≤ (c n:ℝ) := by
    rcases le_total (c n:ℝ) t with h|h
    · exact Or.inl (hsbound.2 h)
    · exact Or.inr ((Real.rpow_le_self_of_le_one htpos.le (h.trans hcn) hν.le).trans h)
  have hpc : P ≤ (B^2/ℓ)*(c n:ℝ) := by
    apply le_of_mul_le_mul_left (a:=ℓ) _ hℓ
    calc ℓ*P ≤ _ := (instancePerturbationRate_bounds hd₀ hsn (c n)).1
         _ ≤ _ := instancePerturbationRate_le_mul_norm_sq (d n) hd₀ (θ n) (c n)
         _ ≤ (c n:ℝ)*B^2 := mul_le_mul_of_nonneg_left
           (pow_le_pow_left₀ (norm_nonneg _) hsn.norm_lt.le 2) (c n).val_nonneg
         _ = _ := by field_simp
  intro V hV μ hμ
  have hr' := hr V hV μ hμ
  have hΔ := polynomial_instanceMeasurementLoss_bounds (c n) ha₀ hL hLU hd hp hsn hcn V hV
  let Δ := measurementLoss (V*diagonal (d n)*Vᵀ) (c n) (rotateFeature V (θ n))
  have hΔ₀ : 0 ≤ Δ := (mul_nonneg hg.le (c n).val_nonneg).trans hΔ.1
  dsimp only at hr' ⊢
  refine ⟨?_, add_le_add le_rfl hr'.2.2.1, ?_⟩
  · refine le_trans ?_ (add_le_add le_rfl hr'.2.1)
    rw [← ENNReal.ofReal_add hΔ₀ (mul_nonneg hK.le (add_nonneg hS hP))]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = m*(min (l^ν) 1*(X+(c n:ℝ))) := mul_assoc ..
      _ ≤ m*(t^ν+(c n:ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hm.le
        rw [mul_add]
        exact add_le_add ((mul_le_mul_of_nonneg_right (min_le_left ..) hx).trans hxl)
          (mul_le_of_le_one_left (c n).val_nonneg (min_le_right ..))
      _ ≤ _ := lower_clean_instance (Real.rpow_nonneg htpos.le _)
        (c n).val_nonneg hS hP hg hC hK hsplit hΔ.1
  · refine (add_le_add le_rfl hr'.2.2.2).trans ?_
    rw [← ENNReal.ofReal_add hΔ₀ (mul_nonneg hJ.le (add_nonneg hS hP))]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ B^2*(c n:ℝ)+J*(v*X+(B^2/ℓ)*(c n:ℝ)) := add_le_add hΔ.2
        (mul_le_mul_of_nonneg_left (add_le_add (hsbound.1.trans hxu) hpc) hJ.le)
      _ = (J*v)*X+(B^2+J*(B^2/ℓ))*(c n:ℝ) := by ring
      _ ≤ up*(X+(c n:ℝ)) := by
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left ..) hx)
          (mul_le_mul_of_nonneg_right (le_max_right ..) (c n).val_nonneg)

end Papers.arxiv_2612_42617
