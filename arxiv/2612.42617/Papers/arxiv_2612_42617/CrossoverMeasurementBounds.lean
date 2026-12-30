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

public import Papers.arxiv_2612_42617.PolynomialStructured
public import Papers.arxiv_2612_42617.WeakDirectionRate

/-! # Minimax measurement and crossover bounds shared by spectral families -/

@[expose] public section

open scoped NNReal

namespace Papers.arxiv_2612_42617

variable {p : ℕ} {d : Fin p → ℝ} {L U ν R : ℝ}

theorem coordinate_le_sourcePerturbation (d : Fin p → ℝ) (i : Fin p) (c ν R : ℝ) :
    R^2 * (c^2 * d i^(ν+1)/(d i+c)^3) ≤ sourcePerturbationRate d c ν R := by
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg R)
  exact (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr <|
    Finset.le_sup (f := fun j => Real.toNNReal (c^2*d j^(ν+1)/(d j+c)^3)) (Finset.mem_univ i))

/-- A spectral ceiling bounds the measurement term at every noise level. -/
theorem boundedSpectrum_perturbation_upper (c : ℝ≥0) (hd : ∀ i, 0 ≤ d i ∧ d i ≤ U)
    (hν : 1 ≤ ν) :
    sourcePerturbationRate d c ν R ≤ (R^2*(max 1 U)^(ν-min ν 2))*(c:ℝ)^(min ν 2) := by
  let s := min ν 2
  have hs₁ : 1 ≤ s := le_min hν (by norm_num)
  have hs₂ : s ≤ 2 := min_le_right ..
  have hsν : s ≤ ν := min_le_left ..
  by_cases hp : 0 < sourcePerturbationRate d c ν R
  · obtain ⟨i, hi, hval⟩ := exists_positive_perturbation_pivot d (fun j => (hd j).1) c hν hp
    rcases eq_zero_or_pos c with rfl | hc
    · rw [hval]
      simpa only [NNReal.coe_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, zero_div] using
        (show 0 ≤ R^2*(max 1 U)^(ν-min ν 2)*(0:ℝ)^(min ν 2) by positivity)
    have hc' : 0 < (c:ℝ) := hc
    have hsum := add_pos hc' hi
    have hhead := ((hd i).2).trans (le_max_right 1 U)
    have hfac := Real.rpow_le_rpow hi.le hhead (sub_nonneg.mpr hsν)
    have htail : (c:ℝ)^(2-s) * (d i)^(s+1) ≤ ((c:ℝ)+d i)^3 := by
      calc
        _ ≤ ((c:ℝ)+d i)^(2-s) * ((c:ℝ)+d i)^(s+1) := by
          apply mul_le_mul
          · exact Real.rpow_le_rpow hc'.le (le_add_of_nonneg_right hi.le) (sub_nonneg.mpr hs₂)
          · exact Real.rpow_le_rpow hi.le (le_add_of_nonneg_left hc'.le) (by linarith)
          · positivity
          · positivity
        _ = _ := by rw [← Real.rpow_add hsum, show (2-s)+(s+1) = (3:ℝ) by ring]; norm_num
    rw [hval]
    apply (div_le_iff₀ (pow_pos hsum 3)).mpr
    change _ ≤ (R^2*(max 1 U)^(ν-s))*(c:ℝ)^s*((c:ℝ)+d i)^3
    calc
      _ = R^2*((d i)^(ν-s))*((c:ℝ)^s)*((c:ℝ)^(2-s)*(d i)^(s+1)) := by
        have hc₂ : (c:ℝ)^s * (c:ℝ)^(2-s) = (c:ℝ)^2 := by
          rw [← Real.rpow_add hc', show s+(2-s) = (2:ℝ) by ring]; norm_num
        have hdν : (d i)^(ν-s)*(d i)^(s+1) = (d i)^(ν+1) := by
          rw [← Real.rpow_add hi]; congr 1; ring
        rw [← hc₂, ← hdν]; ring
      _ ≤ _ := by gcongr
  · exact (le_of_not_gt hp).trans (by positivity)

/-- One positive eigenvalue in a fixed interval supplies the quadratic lower bound. -/
theorem pivot_perturbation_lower_head (c : ℝ≥0) (i : Fin p) (hL : 0 < L)
    (hν : 1 ≤ ν) (hdi : L ≤ d i ∧ d i ≤ U) (hc : (c : ℝ) ≤ 1) :
    (R^2*L^(ν+1)/(U+1)^3)*(c:ℝ)^2 ≤ sourcePerturbationRate d c ν R := by
  have hpos := hL.trans_le hdi.1
  calc
    _ = R^2 * ((c:ℝ)^2*L^(ν+1)/(U+1)^3) := by ring
    _ ≤ R^2 * ((c:ℝ)^2*(d i)^(ν+1)/(d i+c)^3) := by
      gcongr
      · linarith
      · linarith [hdi.2]
    _ ≤ _ := coordinate_le_sourcePerturbation d i c ν R

/-- One eigenvalue comparable to positive noise supplies the source lower bound. -/
theorem pivot_perturbation_lower_crossing (c : ℝ≥0) {K : ℝ} (hK : 0 < K)
    (hν : 1 ≤ ν) (hc : 0 < c) (i : Fin p) (hlo : (c : ℝ) ≤ d i) (hhi : d i ≤ K * c) :
    (R^2/(1+K)^3)*(c:ℝ)^ν ≤ sourcePerturbationRate d c ν R := by
  have hc' : 0 < (c:ℝ) := hc
  have hi := hc'.trans_le hlo
  have hden : d i + c ≤ (1+K)*c := by change d i ≤ K*c at hhi; linarith
  calc
    _ = R^2*((c:ℝ)^2*(c:ℝ)^(ν+1)/(((1+K)*(c:ℝ))^3)) := by
      rw [Real.rpow_add_one hc'.ne', mul_pow]; field_simp
    _ ≤ R^2*((c:ℝ)^2*(d i)^(ν+1)/(d i+c)^3) := by gcongr
    _ ≤ _ := coordinate_le_sourcePerturbation d i c ν R

/-- Sum comparison when a crossover scale is known up to a fixed factor.
Only noise above the lower crossover scale needs a resolved measurement pivot. -/
theorem crossover_measurement_sum_bounds {J H G B R ν : ℝ} (σsq : ℝ≥0)
    (hR : 0 < R) (hν : 1 ≤ ν) (hJ : 0 < J) (hσ : 0 < σsq) (hH : 0 < H) (hG : 0 < G) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ {p n : ℕ} (d : Fin p → ℝ) (c : ℝ≥0) {x : ℝ},
      0 < x → x ≤ cleanCrossoverScale n {d} R ν σsq →
      cleanCrossoverScale n {d} R ν σsq ≤ J*x → (c:ℝ) ≤ 1 →
      H*(c:ℝ)^2 ≤ sourcePerturbationRate d c ν R →
      (x < (c:ℝ) → G*(c:ℝ)^ν ≤ sourcePerturbationRate d c ν R) →
      sourcePerturbationRate d c ν R ≤ B*(c:ℝ)^(min ν 2) →
      let V := x^ν + (c:ℝ)^(min ν 2)
      let S := classStructuredRate n {d} c σsq ν R + sourcePerturbationRate d c ν R
      m*V ≤ S ∧ S ≤ M*V := by
  let C := 2*(2:ℝ)^(ν+1)
  let l := min (R^2/C) (min H G)
  let A := R^2*(2*J)^ν
  have hC : 0 < C := by dsimp [C]; positivity
  have hl : 0 < l := lt_min (by positivity) (lt_min hH hG)
  have hA : 0 < A := by dsimp [A]; positivity
  have hν₀ := zero_le_one.trans hν
  refine ⟨l/2, max A B, half_pos hl, lt_max_of_lt_left hA, ?_⟩
  intro p n d c x hx hxt htx hc₁ head crossing upper
  let t := cleanCrossoverScale n {d} R ν σsq
  let S := classStructuredRate n {d} c σsq ν R
  let P := sourcePerturbationRate d c ν R
  have hstruct := structuredRate_crossover_bounds c σsq (Set.singleton_nonempty
    d) hν₀ hσ (hx.trans_le hxt) rfl
  have hS : 0 ≤ S := classStructuredRate_nonneg (Set.singleton_nonempty d) _ _ _ _
  have hP : 0 ≤ P := by dsimp [P,sourcePerturbationRate]; positivity
  have hclean (hcx : (c:ℝ) ≤ x) : l*x^ν ≤ S := by
    have h := hstruct.2 (hcx.trans hxt)
    change R^2*t^ν ≤ C*S at h
    calc
      _ ≤ (R^2/C)*x^ν := mul_le_mul_of_nonneg_right (min_le_left ..) (Real.rpow_nonneg hx.le _)
      _ = R^2*x^ν/C := by ring
      _ ≤ S := (div_le_iff₀ hC).2 (by
        rw [mul_comm S]
        exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.le hxt hν₀) (sq_nonneg _)).trans h)
  have hhead : l*(c:ℝ)^2 ≤ P :=
    (mul_le_mul_of_nonneg_right ((min_le_right ..).trans (min_le_left H G)) (sq_nonneg _)).trans
      head
  have hpays (hxc : x < (c:ℝ)) : l*(c:ℝ)^(min ν 2) ≤ P := by
    by_cases hv : ν ≤ 2
    · rw [min_eq_left hv]
      exact (mul_le_mul_of_nonneg_right ((min_le_right ..).trans (min_le_right H G))
        (Real.rpow_nonneg c.val_nonneg _)).trans (crossing hxc)
    · simpa only [min_eq_right (le_of_not_ge hv), Real.rpow_two] using hhead
  have hboth : l*x^ν ≤ S+P ∧ l*(c:ℝ)^(min ν 2) ≤ S+P := by
    rcases le_or_gt (c:ℝ) x with hcx | hxc
    · have h1 := (hclean hcx).trans (le_add_of_nonneg_right hP)
      refine ⟨h1, ?_⟩
      by_cases hv : ν ≤ 2
      · rw [min_eq_left hv]
        exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow c.val_nonneg hcx hν₀) hl.le).trans h1
      · rw [min_eq_right (le_of_not_ge hv), Real.rpow_two]
        exact hhead.trans (le_add_of_nonneg_left hS)
    · have h2 := (hpays hxc).trans (le_add_of_nonneg_left hS)
      refine ⟨?_, h2⟩
      apply le_trans _ h2
      apply mul_le_mul_of_nonneg_left _ hl.le
      exact (Real.rpow_le_rpow hx.le hxc.le hν₀).trans
        (Real.rpow_le_rpow_of_exponent_ge (hx.trans hxc) hc₁ (min_le_left ..))
  have hsUpper : S ≤ A*x^ν := calc
    _ ≤ R^2*(2*t)^ν := hstruct.1
    _ ≤ R^2*((2*J)*x)^ν := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply Real.rpow_le_rpow (by dsimp [t]; positivity [hx.trans_le hxt]) _ hν₀
      linarith only [htx]
    _ = A*x^ν := by rw [Real.mul_rpow (by positivity : 0 ≤ 2*J) hx.le]; dsimp [A]; ring
  constructor
  · change (l/2)*(x^ν + (c:ℝ)^(min ν 2)) ≤ S+P
    linarith only [hboth.1, hboth.2]
  · change S+P ≤ max A B*(x^ν+(c:ℝ)^(min ν 2))
    rw [mul_add]
    apply add_le_add
    · exact hsUpper.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg hx.le _))
    · exact upper.trans
        (mul_le_mul_of_nonneg_right (le_max_right A B) (Real.rpow_nonneg c.val_nonneg _))

end Papers.arxiv_2612_42617
