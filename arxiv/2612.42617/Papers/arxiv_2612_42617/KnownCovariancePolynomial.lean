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

public import Papers.arxiv_2612_42617.KnownCovariance
public import Papers.arxiv_2612_42617.PolynomialCount
public import Papers.arxiv_2612_42617.PolynomialScale

/-! # The two polynomial regimes of the known-covariance comparison -/

@[expose] public section

open Filter Matrix
open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2612_42617

variable {n p : ℕ} {a L U ν R t : ℝ} {d : Fin p → ℝ}

/-- The two rates for a known polynomial spectrum. The second branch is only used at
strictly positive measurement variance. -/
noncomputable def knownPolynomialRate (n : ℕ) (a ν c : ℝ) : ℝ :=
  if c ≤ (n:ℝ)^(-(a/(a*ν+1))) then (n:ℝ)^(-(a*ν/(a*ν+1)))
  else (n:ℝ)^(-(a*(ν+1)/(a*(ν+1)+1))) * c^(-(1/(a*(ν+1)+1)))

private theorem structured_axis_mono {x y c : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hc : 0 ≤ c) (hν : 0 < ν) :
    x^(ν+1)/(x+c) ≤ y^(ν+1)/(y+c) := by
  have hy := hx.trans_le hxy
  rw [Real.rpow_add_one hx.ne',Real.rpow_add_one hy.ne',mul_div_assoc,mul_div_assoc]
  apply mul_le_mul (Real.rpow_le_rpow hx.le hxy hν.le) _ (by positivity) (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hxy hc]

/-- Balance the count against the approximation term at one population threshold. -/
theorem polynomial_structured_at_balance (ha : 0 < a) (hL : 0 < L) (hU : 0 < U)
    (hν : 0 < ν) (hd : HasPolynomialSpectrum d a L U) (c σsq : ℝ≥0)
    (ht : 0 < t) (htL : t ≤ L) (hcap : (L / t) ^ a⁻¹ ≤ (p : ℝ))
    (hbal : t ^ (ν + 1) / max t (c : ℝ) = 1 / t ^ a⁻¹ / n) :
    let r := 1/t^a⁻¹/n
    min (R^2/2) ((σsq:ℝ)*L^a⁻¹/2) * r ≤ classStructuredRate n {d} c σsq ν R ∧
    classStructuredRate n {d} c σsq ν R ≤ max (R^2) ((σsq:ℝ)*U^a⁻¹) * r := by
  intro r
  have hr : 0 ≤ r := by unfold r; positivity
  have hm : 0 < max t (c:ℝ) := lt_max_of_lt_left ht
  have ha₁ : R^2/2 * r ≤ R^2 * t^(ν+1)/(t+c) := by
    unfold r
    rw [← hbal]
    calc
      _ = R^2 * t^(ν+1)/(2*max t (c:ℝ)) := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by linarith [le_max_left t (c:ℝ),le_max_right t (c:ℝ)])
  have ha₂ : R^2 * t^(ν+1)/(t+c) ≤ R^2 * r := by
    unfold r
    rw [← hbal,← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) hm
      (max_le (le_add_of_nonneg_right c.coe_nonneg) (le_add_of_nonneg_left ht.le))
  have hl := polynomial_count_lower hd ha ht htL
  have hu := (polynomial_count_upper hd ha hU ht).trans (min_le_right ..)
  rw [min_eq_right hcap,Real.div_rpow hL.le ht.le] at hl
  rw [Real.div_rpow hU.le ht.le] at hu
  constructor
  · apply le_trans _ (structuredRateAt_le_classStructuredRate (Set.mem_singleton d) c σsq ν R ht)
    apply le_min
    · exact (mul_le_mul_of_nonneg_right (min_le_left ..) hr).trans ha₁
    · apply le_trans (mul_le_mul_of_nonneg_right (min_le_right ..) hr)
      calc
        _ = (σsq:ℝ)*(L^a⁻¹/t^a⁻¹/2)/n := by unfold r; ring
        _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl σsq.coe_nonneg)
          (Nat.cast_nonneg _)
  · apply Real.sSup_le _ (mul_nonneg (le_max_of_le_left (sq_nonneg R)) hr)
    rintro _ ⟨e,he,x,hx,rfl⟩
    obtain rfl := Set.mem_singleton_iff.mp he
    rcases le_total x t with hxt|htx
    · apply (min_le_left ..).trans
      apply le_trans _ (ha₂.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hr))
      rw [mul_div_assoc,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (structured_axis_mono hx hxt c.coe_nonneg hν) (sq_nonneg R)
    · apply (min_le_right ..).trans
      apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) hr)
      have hc := (Nat.cast_le (α:=ℝ) |>.mpr (eigenvalueCountAt_antitone e htx)).trans hu
      calc
        _ ≤ (σsq:ℝ)*(U^a⁻¹/t^a⁻¹)/n := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hc σsq.coe_nonneg) (Nat.cast_nonneg _)
        _ = _ := by unfold r; ring

private theorem polynomial_known_pivot (ha : 0 < a) (hν : 0 < ν) (hn : 0 < n)
    {c : ℝ} (_hc : 0 ≤ c) :
    let x := (1/(n:ℝ))^(ν+a⁻¹)⁻¹
    let y := (c/(n:ℝ))^(ν+1+a⁻¹)⁻¹
    ∃ t : ℝ, x ≤ t ∧ t ≤ max x y ∧ t^(ν+1)/max t c = 1/t^a⁻¹/n ∧
      1/t^a⁻¹/n = knownPolynomialRate n a ν c := by
  intro x y
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hv : 0 < ν+a⁻¹ := by positivity
  have hw : 0 < ν+1+a⁻¹ := by positivity
  have hx : 0 < x := by unfold x; positivity
  have hxpow : x^(ν+a⁻¹) = 1/(n:ℝ) := Real.rpow_inv_rpow (by positivity) hv.ne'
  have hx' : x = (n:ℝ)^(-(a/(a*ν+1))) := by
    unfold x
    rw [one_div,Real.inv_rpow hn'.le,Real.rpow_neg hn'.le,
      show (ν+a⁻¹)⁻¹ = a/(a*ν+1) by field_simp]
  unfold knownPolynomialRate
  split
  · rename_i h
    rw [← hx'] at h
    refine ⟨x, le_rfl, le_max_left .., ?_, ?_⟩
    · rw [max_eq_left h,Real.rpow_add_one hx.ne',mul_div_cancel_right₀ _ hx.ne']
      rw [Real.rpow_add hx] at hxpow
      rw [div_right_comm 1,← hxpow,mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hx _).ne']
    · rw [hx', ← Real.rpow_mul hn'.le,one_div,← Real.rpow_neg hn'.le,← Real.rpow_sub_one hn'.ne']
      congr 1
      field_simp
      ring
  · rename_i h
    have hxc : x < c := hx'.trans_lt (not_le.mp h)
    have hcp := hx.trans hxc
    have hy : 0 < y := by unfold y; positivity
    have hypow : y^(ν+1+a⁻¹) = c/(n:ℝ) := Real.rpow_inv_rpow (by positivity) hw.ne'
    have hxy : x ≤ y := by
      apply (Real.rpow_le_rpow_iff hx.le hy.le hw).mp
      rw [hypow,show ν+1+a⁻¹ = ν+a⁻¹+1 by ring,Real.rpow_add_one hx.ne',hxpow]
      simpa [div_eq_mul_inv,mul_comm] using div_le_div_of_nonneg_right hxc.le hn'.le
    have hyc : y ≤ c := by
      apply (Real.rpow_le_rpow_iff hy.le hcp.le hw).mp
      rw [hypow,show ν+1+a⁻¹ = ν+a⁻¹+1 by ring,Real.rpow_add_one hcp.ne']
      have hl := Real.rpow_le_rpow hx.le hxc.le hv.le
      rw [hxpow] at hl
      simpa [div_eq_mul_inv,mul_comm] using mul_le_mul_of_nonneg_right hl hcp.le
    refine ⟨y,hxy,le_max_right ..,?_,?_⟩
    · rw [max_eq_right hyc]
      rw [Real.rpow_add hy] at hypow
      rw [div_right_comm 1,div_eq_div_iff hcp.ne' (Real.rpow_pos_of_pos hy _).ne',hypow]
      ring
    · unfold y
      rw [← Real.rpow_mul (by positivity : 0 ≤ c/(n:ℝ)),Real.div_rpow hcp.le hn'.le,
        one_div,inv_div,div_right_comm,← Real.rpow_sub_one hn'.ne',div_eq_mul_inv,
        ← Real.rpow_neg hcp.le]
      have he : (ν+1+a⁻¹)⁻¹*a⁻¹ = 1/(a*(ν+1)+1) := by field_simp
      rw [he,show 1/(a*(ν+1)+1)-1 = -(a*(ν+1)/(a*(ν+1)+1)) by field_simp; ring]

/-- Specialization of Proposition H.1 to polynomial spectra. The count fits
eventually under a positive
lower aspect ratio. For the noise it suffices that cₙ/n tends to zero. -/
theorem polynomial_knownCovariance_minimax_rate (σsq : ℝ≥0) {φ : ℝ}
    (ha : 0 < a) (hL : 0 < L) (hU : 0 < U) (hR : 0 < R) (hν : 1 ≤ ν)
    (hσ : 0 < σsq) (hφ : 0 < φ) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ {dim : ℕ → ℕ} (c : ℕ → ℝ≥0),
      (∀ᶠ n in atTop, φ ≤ (dim n : ℝ)/n) →
      Tendsto (fun n => (c n : ℝ)/n) atTop (𝓝 0) →
      ∀ᶠ n in atTop, ∀ d : Fin (dim n) → ℝ, HasPolynomialSpectrum d a L U →
        ∀ V : Covariance (dim n), V*Vᵀ = 1 →
          let rate := knownPolynomialRate n a ν (c n)
          let risk := knownCovarianceMinimaxRisk n d V ν R (c n) σsq
          ENNReal.ofReal (m*rate) ≤ risk ∧ risk ≤ ENNReal.ofReal (M*rate) := by
  let m := min (R^2/2) ((σsq:ℝ)*L^a⁻¹/2)
  let M := max (R^2) ((σsq:ℝ)*U^a⁻¹)
  let C := knownCovarianceFactor U ν R σsq
  have hσ' : 0 < (σsq:ℝ) := hσ
  have hC : 0 < C := by unfold C knownCovarianceFactor; positivity
  have hm : 0 < m := lt_min (by positivity) (by positivity)
  have hM : 0 < M := lt_max_of_lt_left (by positivity)
  refine ⟨3/128*m,C*M,by positivity,by positivity,?_⟩
  intro dim c haspect hc
  have hv := zero_lt_one.trans_le hν
  have hsub : (ν+a⁻¹)⁻¹*a⁻¹ < 1 := by
    rw [inv_mul_eq_div,div_lt_one (by positivity)]
    linarith
  have hx := (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).rpow_const_nhds_zero
    (show 0 < (ν+a⁻¹)⁻¹ by positivity)
  have hy := hc.rpow_const_nhds_zero (show 0 < (ν+1+a⁻¹)⁻¹ by positivity)
  have hfit := polynomial_countScale_div_tendsto_zero one_pos hL hsub
  filter_upwards [haspect, eventually_gt_atTop (0:ℕ),hx.eventually_le_const hL,
    hy.eventually_le_const hL,hfit.eventually_le_const hφ] with n hp hn hxL hyL hcap
  intro d hd V hV rate risk
  have hn' : 0 < (n:ℝ) := by positivity
  obtain ⟨t,hxt,htxy,hbal,he⟩ := polynomial_known_pivot ha hv hn (c n).coe_nonneg
  have ht : 0 < t := lt_of_lt_of_le (by positivity) hxt
  have hcap' : (L/t)^a⁻¹ ≤ (dim n:ℝ) := by
    apply le_trans _ ((div_le_div_iff_of_pos_right hn').mp (hcap.trans hp))
    exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left hL.le (by positivity) hxt)
      (by positivity)
  have hbounds := polynomial_structured_at_balance (R:=R) ha hL hU hv hd (c n) σsq ht
    (htxy.trans (max_le hxL hyL)) hcap' hbal
  dsimp only at hbounds
  rw [he] at hbounds
  have hd' (i : Fin (dim n)) : 0 < d i ∧ d i ≤ U := by
    have hi : 1 ≤ ((i.val+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos i.val
    exact ⟨lt_of_lt_of_le (by positivity) (hd i).1,
      (hd i).2.trans (mul_le_of_le_one_right hU.le
        (Real.rpow_le_one_of_one_le_of_nonpos hi (neg_nonpos.mpr ha.le)))⟩
  obtain ⟨hlo,hmid,hhi⟩ := knownCovariance_minimax_matching_rate hn (fun i => (hd' i).1.le)
    (fun i => (hd' i).2) V hV hν hR (c n) σsq hσ
  constructor
  · rw [mul_assoc]
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hbounds.1 (by norm_num :
      (0:ℝ) ≤ 3/128))).trans hlo
  · rw [mul_assoc]
    exact (hmid.trans hhi).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hbounds.2 hC.le))

end Papers.arxiv_2612_42617
