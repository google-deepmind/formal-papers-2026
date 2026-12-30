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

public import Papers.arxiv_2612_42617.ExponentialInstanceSum
public import Papers.arxiv_2612_42617.ExponentialInstanceProfile
public import Papers.arxiv_2612_42617.ExponentialStructured

/-! # The exponential fixed-instance learning functional -/

@[expose] public section

open Filter
open scoped NNReal Topology

namespace Papers.arxiv_2612_42617

/-- The upper measurement profile holds even when the effective rank reaches the
ambient dimension. The lower measurement profile requires that the rank fits. -/
theorem exponential_instance_measurement_profile {η ν L U : ℝ}
    (hη : 0 < η) (hν : 1 < ν) (hL : 0 < L) (hLU : L ≤ U) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ {p : ℕ}, 0 < p → ∀ (d : Fin p → ℝ),
      HasExponentialSpectrum d η L U → ∀ (c : ℝ≥0), (c:ℝ) ≤ Real.exp (-η) →
      let P := exponentialInstanceNoiseProfile ν c
      let N := instancePerturbationSpectrum d ν c
      0 ≤ N ∧ N ≤ u*P ∧ (Real.log (1/(c:ℝ))/η ≤ p → l*P ≤ N) := by
  obtain ⟨v,V,hv,hV,hraw⟩ := exponential_instance_measurement_sum hη hν hL hLU
  obtain ⟨g,G,hg,hG,hhead⟩ := exponentialInstance_head_profile (ν:=ν) hη
  refine ⟨v*g,V*G,mul_pos hv hg,mul_pos hV hG,?_⟩
  intro p hp d hd c hcsmall P N
  rcases eq_zero_or_pos c with rfl | hc
  · simp [N, P, instancePerturbationSpectrum, exponentialInstanceNoiseProfile,
      Real.zero_rpow (by linarith : ν ≠ 0)]
  have hc' : 0 < (c:ℝ) := hc
  have hy : 1 ≤ Real.log (1/(c:ℝ))/η := by
    rw [le_div_iff₀ hη,one_mul,one_div,Real.log_inv]
    linarith [(Real.log_le_log hc' hcsmall).trans_eq (Real.log_exp _)]
  have hr := hraw hp d hd c hc hcsmall
  have hh := hhead hp hc' hy
  let m := min p ⌊Real.log (1/(c:ℝ))/η⌋₊
  let Z := (c:ℝ)^2*exponentialInstanceHead (η*(2-ν)) m
  change v*Z ≤ N ∧ N ≤ V*Z at hr
  change Z ≤ G*P ∧ (Real.log (1/(c:ℝ))/η ≤ p → g*P ≤ Z) at hh
  have hz : 0 ≤ Z := by dsimp [Z,exponentialInstanceHead]; positivity
  refine ⟨(mul_nonneg hv.le hz).trans hr.1,hr.2.trans ?_, fun hfit => le_trans ?_ hr.1⟩
  · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hh.1 hV.le
  · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hh.2 hfit) hv.le

/-- For any vanishing noise sequence, including sequences below the entire
spectrum, the total functional has the same rate as the uncapped formula. -/
theorem exponential_instance_learning_functional_of_aspect_lower {η ν L U φ : ℝ} (σsq : ℝ≥0)
    (hη : 0 < η) (hν : 1 < ν) (hL : 0 < L) (hLU : L ≤ U) (hφ : 0 < φ) (hσ : 0 < σsq) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ {p : ℕ → ℕ} (d : (n : ℕ) → Fin (p n) → ℝ) (c : ℕ → ℝ≥0),
      (∀ᶠ n in atTop, φ ≤ (p n : ℝ)/n) →
      Tendsto (fun n => (c n:ℝ)) atTop (𝓝 0) →
      (∀ᶠ n in atTop, HasExponentialSpectrum (d n) η L U) →
      ∀ᶠ n : ℕ in atTop,
        let V := Real.log n/n + exponentialInstanceNoiseProfile ν (c n)
        let W := classStructuredRate n {d n} (c n) σsq ν 1 +
          instancePerturbationSpectrum (d n) ν (c n)
        m*V ≤ W ∧ W ≤ M*V := by
  obtain ⟨l,u,hl,hu,hstructured⟩ := exponential_structuredRate_eventually σsq hη hL
    (hL.trans_le hLU) (R:=1) zero_lt_one (zero_lt_one.trans hν) hσ
  obtain ⟨g,G,hg,hG,hnoise⟩ := exponential_instance_measurement_profile hη hν hL hLU
  let C := Real.exp 1 + 2
  have hC : 0 < C := by dsimp [C]; positivity
  let k := min (l/(1+C)) (min l g)
  have hk : 0 < k := lt_min (div_pos hl (by positivity)) (lt_min hl hg)
  refine ⟨k,max u G,hk,lt_max_of_lt_left hu,?_⟩
  intro p d c hratio hc hs
  have hstruct := hstructured hφ hratio
  have hfit := exponential_rank_fits_eventually (C:=1) (K:=1) (ν:=1)
    zero_lt_one zero_lt_one zero_lt_one hη hφ hratio
  simp only [inv_one,Real.rpow_one,one_mul] at hfit
  filter_upwards [hstruct,hs,hfit,hratio,hc.eventually_le_const (Real.exp_pos (-η)),
    hc.eventually_le_const zero_lt_one, eventually_gt_atTop (1:ℕ)] with
      n hstr hd hcap hdim' hsmall hc₁ hn
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  let x := Real.log n/n
  let P := exponentialInstanceNoiseProfile ν (c n)
  have hx : 0 < x := div_pos (Real.log_pos hn') (zero_lt_one.trans hn')
  have hp : 0 < p n := by
    by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hdim'; linarith
  have hS := hstr {d n} (Set.singleton_nonempty _) (by simpa using hd) (c n) hc₁
  have hN := hnoise hp (d n) hd (c n) hsmall
  have hP := exponentialInstanceNoiseProfile_bounds hν (c n).val_nonneg hc₁
  change 0 ≤ P ∧ P ≤ C*(c n:ℝ) at hP
  dsimp only at hS hN ⊢
  change k*(x+P) ≤ _ ∧ _ ≤ max u G*(x+P)
  constructor
  · by_cases hcX : (c n:ℝ) ≤ x
    · calc k*(x+P) ≤ k*((1+C)*x) := by
             apply mul_le_mul_of_nonneg_left _ hk.le
             linarith [hP.2.trans (mul_le_mul_of_nonneg_left hcX hC.le)]
           _ = (k*(1+C))*x := (mul_assoc ..).symm
           _ ≤ l*x := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity :
             0<1+C)).mp (min_le_left ..)) hx.le
           _ ≤ _ := hS.1.trans (le_add_of_nonneg_right hN.1)
    · have hcx := le_of_lt (lt_of_not_ge hcX)
      have hpos := hx.trans_le hcx
      have hfit' := (div_le_div_of_nonneg_right
        (Real.log_le_log (one_div_pos.mpr hpos) (one_div_le_one_div_of_le hx hcx)) hη.le).trans hcap
      rw [mul_add]
      exact add_le_add ((mul_le_mul_of_nonneg_right
        ((min_le_right ..).trans (min_le_left l g) : k ≤ l) hx.le).trans hS.1)
        ((mul_le_mul_of_nonneg_right ((min_le_right ..).trans (min_le_right l g) :
          k ≤ g) hP.1).trans (hN.2.2 hfit'))
  · rw [mul_add]
    exact add_le_add (hS.2.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hx.le))
      (hN.2.1.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hP.1))

/-- Specialization to a convergent positive aspect ratio. -/
theorem exponential_instance_learning_functional {η ν L U φ : ℝ} (σsq : ℝ≥0)
    (hη : 0 < η) (hν : 1 < ν) (hL : 0 < L) (hLU : L ≤ U) (hφ : 0 < φ) (hσ : 0 < σsq) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ {p : ℕ → ℕ} (d : (n : ℕ) → Fin (p n) → ℝ) (c : ℕ → ℝ≥0),
      Tendsto (fun n : ℕ => (p n:ℝ)/n) atTop (𝓝 φ) →
      Tendsto (fun n => (c n:ℝ)) atTop (𝓝 0) →
      (∀ᶠ n in atTop, HasExponentialSpectrum (d n) η L U) →
      ∀ᶠ n : ℕ in atTop,
        let V := Real.log n/n + exponentialInstanceNoiseProfile ν (c n)
        let W := classStructuredRate n {d n} (c n) σsq ν 1 +
          instancePerturbationSpectrum (d n) ν (c n)
        m*V ≤ W ∧ W ≤ M*V := by
  obtain ⟨l, u, hl, hu, h⟩ := exponential_instance_learning_functional_of_aspect_lower
    σsq hη hν hL hLU (half_pos hφ) hσ
  exact ⟨l,u,hl,hu,fun d c hdim => h d c (hdim.eventually_const_le (half_lt_self hφ))⟩

end Papers.arxiv_2612_42617
