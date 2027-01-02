/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FiniteScalarEdgeCalculus
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic

/-! # Localization of the upper half-plane solution at a regular left edge -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open scoped ComplexConjugate

private noncomputable def edgeValue {n : ℕ} (γ : ℝ) (r : Fin n → ℝ) (z : ℂ) : ℂ :=
  -(γ:ℂ)/z + (n:ℂ)⁻¹ * ∑ j, (r j:ℂ)/(1+z*r j)

private noncomputable def a (r : ℝ) (z : ℂ) : ℂ := z*r/(1+z*r)

private theorem nonpole (r : ℝ) {z : ℂ} (hz : 0 < z.im) : 1+z*r ≠ 0 := by
  by_cases h : r = 0
  · simp [h]
  intro he
  have := congrArg Complex.im he
  simp at this
  exact this.elim hz.ne' h

private theorem difference {n : ℕ} (γ : ℝ) (r : Fin n → ℝ) {z w : ℂ}
    (hz : z ≠ 0) (hw : w ≠ 0) (hdz : ∀ j, 1+z*r j ≠ 0) (hdw : ∀ j, 1+w*r j ≠ 0) :
    (z-w) * ((γ:ℂ) - (n:ℂ)⁻¹ * ∑ j, a (r j) z * a (r j) w) =
      z*w*(edgeValue γ r z - edgeValue γ r w) := by
  have he (j : Fin n) : (z-w) * (a (r j) z * a (r j) w) =
      z*w*((r j:ℂ)/(1+w*r j) - (r j:ℂ)/(1+z*r j)) := by
    unfold a
    field_simp [hdz j, hdw j]
    ring
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ ↦ he j)
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib] at hs
  unfold edgeValue
  have id : (z-w)*(γ:ℂ) = z*w*(-(γ:ℂ)/z - (-(γ:ℂ)/w)) := by field_simp; ring
  linear_combination id - (n:ℂ)⁻¹ * hs

private theorem ofReal_edgeValue {n : ℕ} (γ : ℝ) (r : Fin n → ℝ) (u : ℝ) :
    edgeValue γ r u = (finiteEdgeMap γ r u : ℂ) := by
  simp [edgeValue,finiteEdgeMap,Complex.ofReal_sum]

private theorem energy {n : ℕ} (γ : ℝ) (r : Fin n → ℝ) {z : ℂ}
    (hz : 0 < z.im) (hv : 0 < (edgeValue γ r z).im) :
    (n:ℝ)⁻¹ * ∑ j, ‖a (r j) z‖^2 < γ := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hvv : edgeValue γ r (conj z) = conj (edgeValue γ r z) := by simp [edgeValue]
  have haa (j : Fin n) : a (r j) (conj z) = conj (a (r j) z) := by simp [a]
  have hd (j : Fin n) : 1 + conj z * (r j : ℂ) ≠ 0 := by
    simpa using (map_ne_zero (starRingEnd ℂ)).mpr (nonpole (r j) hz)
  have h := difference γ r hz0 (by simpa using hz0 : conj z ≠ 0) (fun j ↦ nonpole (r j) hz) hd
  simp only [haa, Complex.mul_conj, hvv] at h
  have hreal : ((γ:ℂ) - (n:ℂ)⁻¹ * ∑ j, (Complex.normSq (a (r j) z):ℂ)) =
      ((γ - (n:ℝ)⁻¹ * ∑ j, Complex.normSq (a (r j) z) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hreal] at h
  have hi := congrArg Complex.im h
  simp only [Complex.mul_im, Complex.sub_im, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_mul, zero_add, add_zero, sub_neg_eq_add,
    Complex.normSq_eq_norm_sq] at hi
  by_contra! he
  have hn := mul_nonpos_of_nonneg_of_nonpos (add_pos hz hz).le (sub_nonpos.mpr he)
  nlinarith [mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hz0)) (add_pos hv hv)]

/-- The imaginary-part equation forces every upper half-plane solution to approach the
critical point as its image approaches the real edge. All constants are independent of
the number of weights and zero weights are allowed. -/
theorem finiteEdgeMap_upperBranch_localization_bound {n : ℕ} (γ : ℝ) (r : Fin n → ℝ)
    {u K : ℝ} (hu : 0 < u) (hK : 0 ≤ K) (hr : ∀ j, |r j| ≤ K)
    (hd : ∀ j, 1+u*r j ≠ 0) (hcrit : finiteEdgeEquation r u = γ)
    {z v : ℂ} (hz : 0 < z.im) (hv : 0 < v.im)
    (hval : -(γ:ℂ)/z + (n:ℂ)⁻¹ * ∑ j, (r j:ℂ)/(1+z*r j) = v) :
    γ * ‖z-(u:ℂ)‖^3 ≤ 2 * ‖v-(finiteEdgeMap γ r u : ℂ)‖ * u^3 * ‖z‖ *
      (1+K*‖z‖)^2 := by
  let b := fun j ↦ u*r j/(1+u*r j)
  let c := (n:ℝ)⁻¹
  let D := ‖z-(u:ℂ)‖
  let T := u*(1+K*‖z‖)
  let f := fun j ↦ a (r j) z
  let S := (γ:ℂ) - (c:ℂ) * ∑ j, f j * (b j:ℂ)
  have hc : 0 ≤ c := by positivity
  have hcγ : c*∑ j, (b j)^2 = γ := hcrit
  have hV : edgeValue γ r z = v := hval
  have hen : c * ∑ j, ‖f j‖^2 ≤ γ := (energy γ r hz (hV ▸ hv)).le
  have hb (j : Fin n) : a (r j) (u:ℂ) = (b j:ℂ) := by simp [a,b]
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hud (j : Fin n) : 1+(u:ℂ)*r j ≠ 0 := by exact_mod_cast hd j
  have hdiff := difference γ r hz0 (by exact_mod_cast hu.ne' : (u:ℂ) ≠ 0)
    (fun j ↦ nonpole (r j) hz) hud
  simp only [hb, ofReal_edgeValue, hV] at hdiff
  have hs : D * ‖S‖ = ‖z‖ * u * ‖v-(finiteEdgeMap γ r u : ℂ)‖ := by
    simpa [D,S,c,f, norm_mul, Real.norm_eq_abs, abs_of_pos hu] using congrArg norm hdiff
  have hsum : c * ∑ j, ‖f j - (b j:ℂ)‖^2 ≤ 2 * ‖S‖ := by
    have hp (j : Fin n) : ‖f j - (b j:ℂ)‖^2 =
        ‖f j‖^2 + (b j)^2 - 2*(f j * (b j:ℂ)).re := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
      simp [Complex.normSq_eq_norm_sq, sq_abs]
    have hRe : S.re = γ - c * ∑ j, (f j * (b j:ℂ)).re := by simp [S,Complex.re_sum]
    simp_rw [hp]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith [Complex.re_le_norm S]
  have hpoint (j : Fin n) : D * |b j| ≤ T * ‖f j - (b j:ℂ)‖ := by
    have hj : (z-(u:ℂ))*(b j:ℂ) =
        (u:ℂ)*(1+z*r j)*(f j - (b j:ℂ)) := by
      rw [← hb]
      dsimp only [f,a]
      field_simp [nonpole (r j) hz,hud j]
      ring
    have hn := congrArg norm hj
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu] at hn
    have hden : ‖1+z*(r j:ℂ)‖ ≤ 1+K*‖z‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm K]
      gcongr
      exact hr j
    change ‖z-(u:ℂ)‖ * |b j| ≤ (u*(1+K*‖z‖))*_
    rw [hn]
    gcongr
  have hsquare (j : Fin n) : D^2*(b j)^2 ≤ T^2*‖f j - (b j:ℂ)‖^2 := by
    have h := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (abs_nonneg _)) (hpoint j) 2
    simpa only [mul_pow,sq_abs] using h
  have hsq := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ)
    (fun j _ ↦ hsquare j)) hc
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hsq
  have hle : γ * D^2 ≤ T^2*(2*‖S‖) := by
    calc γ*D^2 = c*(D^2*∑ j, (b j)^2) := by rw [← hcγ]; ring
         _ ≤ c*(T^2*∑ j, ‖f j-(b j:ℂ)‖^2) := hsq
         _ = T^2*(c*∑ j, ‖f j-(b j:ℂ)‖^2) := by ring
         _ ≤ _ := by gcongr
  calc γ * ‖z-(u:ℂ)‖^3 = D*(γ*D^2) := by dsimp only [D]; ring
       _ ≤ D*(T^2*(2*‖S‖)) := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
       _ = 2*T^2*(D*‖S‖) := by ring
       _ = _ := by rw [hs]; dsimp only [T]; ring

/-- The inverse Stieltjes equation has at most one upper half-plane solution when the
spectral argument has strictly positive imaginary part, also for signed weights. -/
theorem finiteEdgeMap_upperBranch_unique {n : ℕ} (γ : ℝ) (r : Fin n → ℝ) {z w v : ℂ}
    (hz : 0 < z.im) (hw : 0 < w.im) (hv : 0 < v.im)
    (hvalz : -(γ:ℂ)/z + (n:ℂ)⁻¹ * ∑ j, (r j:ℂ)/(1+z*r j) = v)
    (hvalw : -(γ:ℂ)/w + (n:ℂ)⁻¹ * ∑ j, (r j:ℂ)/(1+w*r j) = v) : z = w := by
  have hVz : edgeValue γ r z = v := hvalz
  have hVw : edgeValue γ r w = v := hvalw
  have hE := energy γ r hz (hVz ▸ hv)
  have hF := energy γ r hw (hVw ▸ hv)
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hw0 : w ≠ 0 := by intro h; simp [h] at hw
  have h := difference γ r hz0 hw0 (fun j ↦ nonpole (r j) hz) (fun j ↦ nonpole (r j) hw)
  rw [hVz, hVw, sub_self, mul_zero] at h
  rcases mul_eq_zero.mp h with h | h
  · exact sub_eq_zero.mp h
  have h₁ : 0 ≤ (n:ℝ)⁻¹ := by positivity
  have hpt (j : Fin n) :
      2*‖a (r j) z * a (r j) w‖ ≤ ‖a (r j) z‖^2 + ‖a (r j) w‖^2 := by
    rw [norm_mul]
    nlinarith [sq_nonneg (‖a (r j) z‖-‖a (r j) w‖)]
  have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ)
    (fun j _ ↦ hpt j)) h₁
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  have he := congrArg norm (sub_eq_zero.mp h)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_inv, Complex.norm_natCast] at he
  have ht := mul_le_mul_of_nonneg_left
    (norm_sum_le (Finset.univ : Finset (Fin n)) (fun j ↦ a (r j) z * a (r j) w)) h₁
  exfalso
  nlinarith [le_abs_self γ]

end Papers.arxiv_2612_50207
