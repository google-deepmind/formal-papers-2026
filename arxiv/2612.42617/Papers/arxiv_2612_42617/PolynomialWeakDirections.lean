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

public import Papers.arxiv_2612_42617.PolynomialCount
public import Papers.arxiv_2612_42617.PolynomialScale
public import Papers.arxiv_2612_42617.MatchingRateComparison

/-! # Weak directions when the polynomial measurement term dominates -/

@[expose] public section

open Filter
open scoped NNReal Topology

namespace Papers.arxiv_2612_42617

/-- A dimension-free linear bound for the minimax perturbation term at a
bounded spectrum. This weaker estimate already detects enough weak directions. -/
theorem sourcePerturbationRate_le_linear {p : ℕ} (d : Fin p → ℝ) {U ν R : ℝ}
    (c : ℝ≥0) (hν : 1 ≤ ν) (hU : 0 ≤ U) (hd : ∀ i, 0 ≤ d i ∧ d i ≤ U) :
    sourcePerturbationRate d c ν R ≤ (R^2*U^(ν-1))*(c:ℝ) := by
  by_cases hP : 0 < sourcePerturbationRate d c ν R
  · obtain ⟨i, hi, heq⟩ := exists_positive_perturbation_pivot d (fun i => (hd i).1) c hν hP
    have hx : 0 < (c:ℝ)+d i := add_pos_of_nonneg_of_pos c.val_nonneg hi
    have hpow := Real.rpow_le_rpow hi.le (hd i).2 (sub_nonneg.mpr hν)
    have hmul : (c:ℝ)*(d i)^2 ≤ ((c:ℝ)+d i)^3 := by
      rw [show ((c:ℝ)+d i)^3 = ((c:ℝ)+d i)*((c:ℝ)+d i)^2 by ring]
      exact mul_le_mul (le_add_of_nonneg_right hi.le)
        (pow_le_pow_left₀ hi.le (le_add_of_nonneg_left c.val_nonneg) 2) (sq_nonneg _) hx.le
    rw [heq, show ν+1 = (ν-1)+2 by ring, Real.rpow_add hi, Real.rpow_two]
    apply (div_le_iff₀ (pow_pos hx 3)).2
    calc
      _ = (R^2*(c:ℝ)*((d i)^(ν-1)))*((c:ℝ)*(d i)^2) := by ring
      _ ≤ (R^2*(c:ℝ)*U^(ν-1))*((c:ℝ)+d i)^3 := mul_le_mul
        (mul_le_mul_of_nonneg_left hpow (by positivity)) hmul (by positivity) (by positivity)
      _ = _ := by ring
  · exact (le_of_not_gt hP).trans (by positivity)

/-- A fixed head yields structured risk at least σ²/n. Hence dominance forces
c ≥ C/n. For a > 1 only o(n) clean eigenvalues exceed C/n, uniformly over all
spectra in the family. -/
theorem polynomial_weakDirections_eventually {dim : ℕ → ℕ}
    {spectra : (n : ℕ) → Set (Fin (dim n) → ℝ)} {c : ℕ → ℝ≥0} {σsq : ℝ≥0}
    {a L U R ν φlo : ℝ} (ha : 1 < a) (hL : 0 < L) (hU : 0 < U) (hR : 0 < R)
    (hσ : 0 < σsq) (hν : 1 ≤ ν) (hφlo : 0 < φlo)
    (haspect : ∀ᶠ n in atTop, φlo ≤ (dim n : ℝ) / n)
    (hnoise : ∀ᶠ n in atTop, (c n : ℝ) ≤ 1)
    (hspectra : ∀ᶠ n in atTop, ∀ d ∈ spectra n, HasPolynomialSpectrum d a L U) :
    ∀ᶠ n in atTop, HasWeakDirectionBound n (spectra n) (c n) σsq ν R (φlo/2) := by
  let C := R^2*U^(ν-1)
  let B := (σsq:ℝ)/C
  have hσ' : 0 < (σsq:ℝ) := hσ
  have hC : 0 < C := by dsimp [C]; positivity
  have hB : 0 < B := div_pos hσ' hC
  have ha' := zero_lt_one.trans ha
  have hcounts : Tendsto (fun n : ℕ => (U/(B/n))^a⁻¹ / n) atTop (𝓝 0) := by
    simpa using polynomial_countScale_div_tendsto_zero (a := a) (e := 1) hB hU
      (by simpa using (inv_lt_one_of_one_lt₀ ha))
  have hhead := (tendsto_const_div_atTop_nhds_zero_nat (σsq:ℝ)).eventually_le_const
    (show 0 < R^2*L^(ν+1)/(L+1) by positivity)
  filter_upwards [haspect, hnoise, hspectra, hcounts.eventually_le_const (half_pos hφlo),
    hhead, eventually_gt_atTop (0:ℕ)] with n hp hc hs hcount hbudget hn
  intro d hd hdom
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hdim := (le_div_iff₀ hn').mp hp
  have hp' : 0 < dim n := by
    exact_mod_cast (mul_pos hφlo hn').trans_le hdim
  let i : Fin (dim n) := ⟨0,hp'⟩
  have hgap : L ≤ d i := by simpa [i] using ((hs d hd) i).1
  have hactive : 1 ≤ eigenvalueCountAt d L := Finset.card_pos.mpr
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgap⟩⟩
  have hstructured : (σsq:ℝ)/n ≤ classStructuredRate n {d} (c n) σsq ν R := by
    apply le_trans _ (structuredRateAt_le_classStructuredRate
      (Set.mem_singleton d) (c n) σsq ν R hL)
    change _ ≤ min _ ((σsq:ℝ)*eigenvalueCountAt d L/n)
    apply le_min
    · exact hbudget.trans (div_le_div_of_nonneg_left (by positivity)
        (add_pos_of_pos_of_nonneg hL (c n).val_nonneg)
        (by linarith))
    · apply div_le_div_of_nonneg_right _ hn'.le
      exact le_mul_of_one_le_right σsq.val_nonneg (by exact_mod_cast hactive)
  have hbound (j : Fin (dim n)) : 0 ≤ d j ∧ d j ≤ U := by
    have hrank : 1 ≤ (((j.val+1 : ℕ) : ℝ)) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    refine ⟨le_trans (by positivity : 0 ≤ L*(((j.val+1 : ℕ) : ℝ))^(-a)) (((hs d hd) j).1), ?_⟩
    exact ((hs d hd) j).2.trans (mul_le_of_le_one_right hU.le
      (Real.rpow_le_one_of_one_le_of_nonpos hrank (neg_nonpos.mpr ha'.le)))
  have hnoiseLower : B/(n:ℝ) ≤ (c n:ℝ) := by
    have h := (hstructured.trans hdom.le).trans
      (sourcePerturbationRate_le_linear d (c n) hν hU.le hbound)
    dsimp only [B]
    rw [div_right_comm]
    apply (div_le_iff₀ hC).mpr
    rw [mul_comm]
    exact h
  have hstrong : ((Finset.univ.filter fun j => ¬ d j ≤ (c n:ℝ)).card : ℝ) ≤ (φlo/2)*n := by
    have hsub : (Finset.univ.filter fun j => ¬ d j ≤ (c n:ℝ)) ⊆
        Finset.univ.filter fun j => B/n ≤ d j := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnoiseLower.trans
        (lt_of_not_ge (Finset.mem_filter.mp hj).2).le⟩
    have hb := polynomial_count_upper (hs d hd) ha' hU (div_pos hB hn')
    exact (show ((Finset.univ.filter fun j => ¬ d j ≤ (c n:ℝ)).card :
      ℝ) ≤ eigenvalueCountAt d (B/n) by
      exact_mod_cast Finset.card_le_card hsub).trans ((hb.trans (min_le_right
        ..)).trans ((div_le_iff₀ hn').mp hcount))
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun j => d j ≤ (c n:ℝ))
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  have hreal := congrArg (fun k : ℕ => (k:ℝ)) hsum
  push_cast at hreal
  linarith only [hstrong, hreal, hdim]

end Papers.arxiv_2612_42617
