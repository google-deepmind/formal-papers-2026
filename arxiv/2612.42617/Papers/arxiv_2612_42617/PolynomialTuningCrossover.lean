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

public import Papers.arxiv_2612_42617.PolynomialTuningSpectrum
public import Papers.arxiv_2612_42617.PolynomialScale

/-! # A polynomial comparison class with an exact prescribed crossover -/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2612_42617

private theorem classCount_le_real_of_pointwise {p : ℕ} {S : Set (Fin p → ℝ)} (hne : S.Nonempty)
    {t u : ℝ} (hb : ∀ d ∈ S, (eigenvalueCountAt d t : ℝ) ≤ u) :
      (classEigenvalueCount S t : ℝ) ≤ u := by
  have hcap : BddAbove ((fun d => eigenvalueCountAt d t) '' S) := by
    refine ⟨p, ?_⟩
    rintro _ ⟨d, hd, rfl⟩
    exact (Finset.card_filter_le ..).trans_eq (by simp)
  obtain ⟨d, hd, heq⟩ := Nat.sSup_mem (hne.image (fun d => eigenvalueCountAt d t)) hcap
  exact (show eigenvalueCountAt d t = classEigenvalueCount S t from heq) ▸ hb d hd

/-- Enlarging the radius and the upper polynomial envelope by fixed constants
permits an exact realization of the tuning printed in the polynomial corollary.
The enlargement contains the original spectra in their original dimensions. -/
theorem polynomial_tuning_class {a L U R ν σ φlo : ℝ}
    (ha : 0 < a) (hL : 0 < L) (hLU : L ≤ U) (hR : 0 < R)
    (hν : 0 < ν) (hσ : 0 < σ) (hφ : 0 < φlo) :
    ∃ R' U' : ℝ, R ≤ R' ∧ 0 < R' ∧ U ≤ U' ∧ ∀ {p : ℕ → ℕ},
      (∀ᶠ n : ℕ in atTop, φlo ≤ (p n : ℝ)/n) →
      ∀ᶠ n : ℕ in atTop, ∀ S : Set (Fin (p n) → ℝ), S.Nonempty →
        (∀ d ∈ S, HasPolynomialSpectrum d a L U) →
        ∃ T : Set (Fin (p n) → ℝ), S ⊆ T ∧ T.Nonempty ∧
          (∀ d ∈ T, HasPolynomialSpectrum d a L U') ∧
          cleanCrossoverScale n T R' ν σ = (σ/n)^(a/(a*ν+1)) := by
  let R' := R+1+U^a⁻¹
  let K := R'^2
  have hU := hL.trans_le hLU
  have hU₀ : 0 ≤ U^a⁻¹ := by positivity
  have hR₁ : 1 ≤ R' := by dsimp only [R']; linarith
  have hR' := zero_lt_one.trans_le hR₁
  have hRK : R' ≤ K := by simpa only [K, sq] using le_mul_of_one_le_left hR'.le hR₁
  have hK := hR₁.trans hRK
  have hUK : U^a⁻¹ ≤ K := (show U^a⁻¹ ≤ R' by dsimp only [R']; linarith).trans hRK
  have hKpos := zero_lt_one.trans_le hK
  refine ⟨R', max U ((K+1)^a), by dsimp [R']; linarith, hR', le_max_left .., ?_⟩
  intro p hp
  let e := a/(a*ν+1)
  let x (n : ℕ) := (σ/n)^e
  have he : 0 < e := by dsimp [e]; positivity
  have hsub : e*a⁻¹ < 1 := by
    dsimp only [e]
    rw [div_mul_eq_mul_div, mul_inv_cancel₀ ha.ne']
    exact (div_lt_one (by positivity)).mpr (by linarith [mul_pos ha hν])
  have hxlim : Tendsto x atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat σ).rpow_const_nhds_zero he
  have hcap := (polynomial_countScale_div_tendsto_zero (e :=
    e) hσ zero_lt_one hsub).eventually_le_const
    (div_pos hφ hKpos)
  filter_upwards [hp, hxlim.eventually_le_const zero_lt_one, hcap, eventually_gt_atTop (0:ℕ)]
    with n hdim hsmall hcount hn
  intro S hne hs
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hx : 0 < x n := Real.rpow_pos_of_pos (div_pos hσ hn') _
  have hcount' : ((x n)^(-a⁻¹))/(n:ℝ) ≤ φlo/K := by
    simpa only [x, one_div, ← Real.rpow_neg_eq_inv_rpow] using hcount
  have hkfit : ⌈K*(x n)^(-a⁻¹)⌉₊ ≤ p n := by
    apply Nat.ceil_le.mpr
    apply le_trans _ ((le_div_iff₀ hn').mp hdim)
    have := (le_div_iff₀ hKpos).mp hcount'
    calc
      K*(x n)^(-a⁻¹) = ((x n)^(-a⁻¹)/(n:ℝ)*K)*n := by field_simp
      _ ≤ φlo*n := mul_le_mul_of_nonneg_right this hn'.le
  obtain ⟨z, hz, hzx, hzs⟩ := polynomial_exists_tuning_spectrum ha hL hLU hK hx hsmall hkfit
  let T := insert z S
  have hzT : z ∈ T := mem_insert _ _
  have hneT : T.Nonempty := ⟨z,hzT⟩
  refine ⟨T, subset_insert z S, hneT, ?_, ?_⟩
  · intro d hd
    rcases Set.mem_insert_iff.mp hd with rfl | h
    · exact hz
    · intro i
      exact ⟨(hs d h i).1, (hs d h i).2.trans (mul_le_mul_of_nonneg_right
        (le_max_left ..) (by positivity))⟩
  have hpower : (x n)^ν * (x n)^a⁻¹ = σ/n := by
    rw [← Real.rpow_add hx]
    change ((σ/n)^e)^(ν+a⁻¹) = _
    rw [← Real.rpow_mul (div_pos hσ hn').le]
    have hid : e*(ν+a⁻¹) = 1 := by dsimp [e]; field_simp
    rw [hid, Real.rpow_one]
  have hbalance : R'^2*(x n)^ν = σ*(K*(x n)^(-a⁻¹))/n := by
    have h := (eq_div_iff (Real.rpow_pos_of_pos hx a⁻¹).ne').mpr hpower
    rw [Real.rpow_neg hx.le, h]
    dsimp only [K]
    ring
  let scales := {s : ℝ | 0 < s ∧ R'^2*s^ν ≤ σ*classEigenvalueCount T s/n}
  have hmem : x n ∈ scales := by
    refine ⟨hx, hbalance.trans_le (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ hσ.le) hn'.le)⟩
    exact hzx.trans (by exact_mod_cast eigenvalueCountAt_le_class hzT (x n))
  have hub : ∀ s ∈ scales, s ≤ x n := by
    rintro s ⟨hs', hbudget⟩
    by_contra! hgt
    have hupper : (classEigenvalueCount T s:ℝ) ≤ (U/s)^a⁻¹ := by
      apply classCount_le_real_of_pointwise hneT
      intro d hd
      rcases Set.mem_insert_iff.mp hd with rfl | hd
      · exact hzs s hgt
      · exact (polynomial_count_upper (hs d hd) ha hU hs').trans (min_le_right ..)
    have hcounts : (classEigenvalueCount T s:ℝ) ≤ K*(x n)^(-a⁻¹) := by
      apply hupper.trans
      rw [Real.div_rpow hU.le hs'.le, Real.rpow_neg hx.le, ← div_eq_mul_inv]
      exact div_le_div₀ hKpos.le hUK (Real.rpow_pos_of_pos hx _)
        (Real.rpow_le_rpow hx.le hgt.le (inv_nonneg.mpr ha.le))
    have hright := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcounts hσ.le) hn'.le
    rw [← hbalance] at hright
    exact (not_le_of_gt (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx.le hgt hν)
      (sq_pos_of_pos hR'))) (hbudget.trans hright)
  exact le_antisymm (csSup_le ⟨_,hmem⟩ hub) (le_csSup ⟨_,hub⟩ hmem)

/-- A sequence version of the exact comparison-class construction. -/
theorem polynomial_tuning_class_sequence {a L U R ν σ φlo : ℝ}
    (ha : 0 < a) (hL : 0 < L) (hLU : L ≤ U) (hR : 0 < R)
    (hν : 0 < ν) (hσ : 0 < σ) (hφ : 0 < φlo) :
    ∃ R' U' : ℝ, R ≤ R' ∧ 0 < R' ∧ U ≤ U' ∧ ∀ {p : ℕ → ℕ}
      (S : (n : ℕ) → Set (Fin (p n) → ℝ)),
      (∀ᶠ n : ℕ in atTop, φlo ≤ (p n : ℝ)/n) →
      (∀ᶠ n in atTop, (S n).Nonempty) → (∀ᶠ n in atTop, ∀ d ∈ S n, HasPolynomialSpectrum d a L U) →
      ∃ T : (n : ℕ) → Set (Fin (p n) → ℝ),
        (∀ᶠ n in atTop, S n ⊆ T n) ∧ (∀ᶠ n in atTop, (T n).Nonempty) ∧
        (∀ᶠ n in atTop, ∀ d ∈ T n, HasPolynomialSpectrum d a L U') ∧
        (∀ᶠ n in atTop, cleanCrossoverScale n (T n) R' ν σ = (σ/n)^(a/(a*ν+1))) := by
  classical
  obtain ⟨R', U', hRR, hR', hUU, h⟩ := polynomial_tuning_class ha hL hLU hR hν hσ hφ
  refine ⟨R', U', hRR, hR', hUU, ?_⟩
  intro p S hp hne hs
  let ok (n : ℕ) (V : Set (Fin (p n) → ℝ)) := S n ⊆ V ∧ V.Nonempty ∧
    (∀ d ∈ V, HasPolynomialSpectrum d a L U') ∧ cleanCrossoverScale n V R' ν σ = (σ/n)^(a/(a*ν+1))
  have hex : ∀ᶠ n in atTop, ∃ V, ok n V := by
    filter_upwards [h hp, hne, hs] with n hex hne hs
    exact hex (S n) hne hs
  let T (n : ℕ) := if h : ∃ V, ok n V then Classical.choose h else S n
  have ht : ∀ᶠ n in atTop, ok n (T n) := hex.mono fun n h => by
    simpa only [T, dite_eq_left h] using Classical.choose_spec h
  exact ⟨T, ht.mono fun _ h => h.1, ht.mono fun _ h => h.2.1,
    ht.mono fun _ h => h.2.2.1, ht.mono fun _ h => h.2.2.2⟩

end Papers.arxiv_2612_42617
