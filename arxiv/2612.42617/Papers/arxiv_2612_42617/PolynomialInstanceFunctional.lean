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

public import Papers.arxiv_2612_42617.PolynomialInstanceSum
public import Papers.arxiv_2612_42617.PolynomialInstanceUncapping

/-! # Closed form of the fixed-instance polynomial learning rate -/

@[expose] public section

open Filter
open scoped NNReal Topology

namespace Papers.arxiv_2612_42617

/-- The separate measurement term always obeys the upper profile. It has a
matching lower bound whenever the uncapped counting scale fits in the dimension. -/
theorem polynomial_instance_measurement_profile {a ν L U : ℝ}
    (ha : 1 < a) (hν : 1 < ν) (hL : 0 < L) (hLU : L ≤ U) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ {p : ℕ}, 0 < p → ∀ (d : Fin p → ℝ),
      HasPolynomialSpectrum d a L U → ∀ (c : ℝ≥0), (c:ℝ) ≤ 1 →
      let P := polynomialInstanceNoiseProfile ν c
      let N := instancePerturbationSpectrum d ν c
      0 ≤ N ∧ N ≤ M*P ∧ ((1/(c:ℝ))^a⁻¹ ≤ (p:ℝ) → m*P ≤ N) := by
  obtain ⟨v,V,hv,hV,hraw⟩ := polynomial_instance_measurement_sum (zero_lt_one.trans ha) hν hL hLU
  obtain ⟨g,G,hg,hG,hhead⟩ := polynomial_head_sum_bounds (a*(2-ν))
  obtain ⟨l,hl,hprof⟩ := polynomialInstance_head_profile (ν:=ν) ha
  refine ⟨v*g*l, V*G, by positivity, by positivity, ?_⟩
  intro p hp d hd c hc₁ P N
  rcases eq_zero_or_pos c with rfl | hc
  · simp [N, P, polynomialInstanceNoiseProfile,
      Real.zero_rpow (by linarith : ν ≠ 0)]
  have hc' : 0 < (c:ℝ) := hc
  let s := a*(2-ν)
  let y := (1/(c:ℝ))^a⁻¹
  let m := min p ⌊y⌋₊
  have hy : 1 ≤ y := Real.one_le_rpow ((one_le_div hc').mpr hc₁)
    (by positivity [zero_lt_one.trans ha])
  have hm : 0 < m := lt_min hp (Nat.le_floor (by simpa only [Nat.cast_one] using hy))
  have hh := hhead m hm
  have hr := hraw hp d hd c hc hc₁
  have hb := hprof hp hc' hc₁
  let h := polynomialHeadRate s m
  let H := ∑ j ∈ Finset.range m, ((j+1:ℕ):ℝ)^(s-1)
  change g*h ≤ H ∧ H ≤ G*h at hh
  change v*((c:ℝ)^2*H) ≤ N ∧ N ≤ V*((c:ℝ)^2*H) at hr
  change (c:ℝ)^2*h ≤ P ∧ (y ≤ (p:ℝ) → l*P ≤ (c:ℝ)^2*h) at hb
  have hN : 0 ≤ N := (show 0 ≤ v*((c:ℝ)^2*H) by dsimp [H]; positivity).trans hr.1
  refine ⟨hN, hr.2.trans ?_, fun hfits => le_trans ?_ hr.1⟩
  · calc V*((c:ℝ)^2*H) ≤ V*((c:ℝ)^2*(G*h)) := by gcongr; exact hh.2
         _ = (V*G)*((c:ℝ)^2*h) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hb.1 (mul_nonneg hV.le hG.le)
  · calc (v*g*l)*P = (v*g)*(l*P) := by ring
         _ ≤ (v*g)*((c:ℝ)^2*h) := mul_le_mul_of_nonneg_left (hb.2 hfits) (mul_nonneg hv.le hg.le)
         _ = v*((c:ℝ)^2*(g*h)) := by ring
         _ ≤ _ := by gcongr; exact hh.1

/-- Uniform two-sided rate of the entire functional, including measurement
variances below the smallest eigenvalue and zero variance. -/
theorem polynomial_instance_learning_functional_of_aspect_lower {a ν L U φ : ℝ} (σsq : ℝ≥0)
    (ha : 1 < a) (hν : 1 < ν) (hL : 0 < L) (hLU : L ≤ U) (hφ : 0 < φ) (hσ : 0 < σsq) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ {p : ℕ → ℕ} (d : (n : ℕ) → Fin (p n) → ℝ) (c : ℕ → ℝ≥0),
      (∀ᶠ n in atTop, φ ≤ (p n : ℝ)/n) →
      Tendsto (fun n => (c n:ℝ)) atTop (𝓝 0) →
      (∀ᶠ n in atTop, HasPolynomialSpectrum (d n) a L U) →
      ∀ᶠ n : ℕ in atTop,
        let V := (n:ℝ)^(-(a*ν/(a*ν+1))) + polynomialInstanceNoiseProfile ν (c n)
        let W := classStructuredRate n {d n} (c n) σsq ν 1 +
          instancePerturbationSpectrum (d n) ν (c n)
        m*V ≤ W ∧ W ≤ M*V := by
  let e := a/(a*ν+1)
  let l := ((σsq:ℝ)*L^a⁻¹/(2*(1:ℝ)^2))^e
  let u := ((σsq:ℝ)*U^a⁻¹/(1:ℝ)^2)^e
  have ha₀ := zero_lt_one.trans ha
  have hν₀ := zero_lt_one.trans hν
  have hU := hL.trans_le hLU
  have hσ' : 0 < (σsq:ℝ) := hσ
  have hl : 0 < l := by dsimp [l]; positivity
  have hu : 0 < u := by dsimp [u]; positivity
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨m,M,hm,_,hnoise⟩ := polynomial_instance_measurement_profile ha hν hL hLU
  obtain ⟨v,V,hv,hV,hscale⟩ := polynomialInstance_uncap_total (M:=M) σsq ha hν (div_pos hu hl) hm hσ
  refine ⟨v * min (l^ν) 1, V * max (l^ν) 1,
    mul_pos hv (lt_min (Real.rpow_pos_of_pos hl _) one_pos),
    mul_pos hV (lt_max_of_lt_right one_pos), ?_⟩
  intro p d c hratio hc hs
  have hlast := polynomialInstance_cap_below_clean ha hν hl hφ hratio
  have hcross := polynomial_crossover_eventually (R:=1) (ν:=ν) (σ:=(σsq:ℝ)) ha₀ hL hU
    zero_lt_one hν₀ hσ hφ hratio
  have hlim := ((tendsto_rpow_neg_atTop he).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul l
  have hsmall : ∀ᶠ n : ℕ in atTop, l*(n:ℝ)^(-e) ≤ 1 := by
    have hh : Tendsto (fun n : ℕ => l*(n:ℝ)^(-e)) atTop (𝓝 0) := by simpa
      [Function.comp_def] using hlim
    exact hh.eventually_le_const zero_lt_one
  filter_upwards [hcross,hs,hlast,hsmall,hratio,hc.eventually_le_const zero_lt_one,
    eventually_gt_atTop (0:ℕ)] with n hn hd hcap hx₁ hratio' hc₁ hn₀
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn₀
  have hp : 0 < p n := by
    by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hratio'; linarith
  have hcand := hn {d n} (Set.singleton_nonempty _) (fun d' hd' =>
    (Set.mem_singleton_iff.mp hd').symm ▸ hd)
  let z := (n:ℝ)^(-(a*ν/(a*ν+1)))
  let x := l*(n:ℝ)^(-e)
  have hx : 0 < x := mul_pos hl (Real.rpow_pos_of_pos hn' _)
  have hux : u*(n:ℝ)^(-e) = (u/l)*x := by dsimp [x]; field_simp
  have hN := hnoise hp (d n) hd (c n) hc₁
  have hcomp := hscale (d n) (c n) hp hx hx₁ hc₁ hcap hcand.1
    (hcand.2.1.trans_eq hux) hN.1 hN.2.1 hN.2.2
  have hxν : x^ν = l^ν*z := by
    rw [show x = l*(n:ℝ)^(-e) from rfl, Real.mul_rpow hl.le (Real.rpow_nonneg hn'.le _),
      ← Real.rpow_mul hn'.le]
    dsimp [z,e]; congr 2; ring
  dsimp only at hcomp ⊢
  rw [hxν] at hcomp
  let P := polynomialInstanceNoiseProfile ν (c n)
  have hz : 0 ≤ z := Real.rpow_nonneg hn'.le _
  have hP : 0 ≤ P := (Real.rpow_nonneg (c n).val_nonneg _).trans
    (polynomialInstanceNoiseProfile_bounds hν (c n).val_nonneg hc₁).1
  constructor
  · refine le_trans ?_ hcomp.1
    rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ hv.le
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left ..) hz)
      (mul_le_of_le_one_left hP (min_le_right ..))
  · refine hcomp.2.trans ?_
    rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ hV.le
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left ..) hz)
      (le_mul_of_one_le_left hP (le_max_right ..))

/-- Specialization to a convergent positive aspect ratio. -/
theorem polynomial_instance_learning_functional {a ν L U φ : ℝ} (σsq : ℝ≥0)
    (ha : 1 < a) (hν : 1 < ν) (hL : 0 < L) (hLU : L ≤ U) (hφ : 0 < φ) (hσ : 0 < σsq) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ {p : ℕ → ℕ} (d : (n : ℕ) → Fin (p n) → ℝ) (c : ℕ → ℝ≥0),
      Tendsto (fun n : ℕ => (p n:ℝ)/n) atTop (𝓝 φ) →
      Tendsto (fun n => (c n:ℝ)) atTop (𝓝 0) →
      (∀ᶠ n in atTop, HasPolynomialSpectrum (d n) a L U) →
      ∀ᶠ n : ℕ in atTop,
        let V := (n:ℝ)^(-(a*ν/(a*ν+1))) + polynomialInstanceNoiseProfile ν (c n)
        let W := classStructuredRate n {d n} (c n) σsq ν 1 +
          instancePerturbationSpectrum (d n) ν (c n)
        m*V ≤ W ∧ W ≤ M*V := by
  obtain ⟨l, u, hl, hu, h⟩ := polynomial_instance_learning_functional_of_aspect_lower
    σsq ha hν hL hLU (half_pos hφ) hσ
  exact ⟨l,u,hl,hu,fun d c hdim => h d c (hdim.eventually_const_le (half_lt_self hφ))⟩

end Papers.arxiv_2612_42617
