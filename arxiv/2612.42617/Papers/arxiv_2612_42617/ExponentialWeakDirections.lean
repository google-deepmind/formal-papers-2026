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

public import Papers.arxiv_2612_42617.ExponentialScale
public import Papers.arxiv_2612_42617.PolynomialWeakDirections

/-! # Weak directions for exponential envelopes in proportional dimension -/

@[expose] public section

open Filter
open scoped NNReal Topology

namespace Papers.arxiv_2612_42617

/-- The count at any fixed multiple of 1/n grows at most logarithmically,
uniformly over exponential envelopes. -/
theorem exponential_count_at_inverse_sample {η U B ε : ℝ} (hη : 0 < η)
    (hU : 0 < U) (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {p : ℕ} {L : ℝ} (d : Fin p → ℝ), HasExponentialSpectrum d η L U →
      (eigenvalueCountAt d (B/n) : ℝ) ≤ ε*n := by
  have hconst := tendsto_const_div_atTop_nhds_zero_nat (Real.log (U/B))
  have hlim : Tendsto (fun n : ℕ => (Real.log (U/B)/n + Real.log n/n)/η) atTop (𝓝 0) := by
    simpa using (hconst.add exponential_log_div_nat_tendsto).div_const η
  filter_upwards [eventually_gt_atTop (0:ℕ), hlim.eventually_le_const hε,
    (tendsto_const_div_atTop_nhds_zero_nat B).eventually_le_const hU] with n hn hnε hnU
  intro p L d hd
  have hn' := Nat.cast_pos (α:=ℝ).mpr hn
  have h := (exponential_count_upper hd hη hU (div_pos hB hn') hnU).trans (min_le_right ..)
  calc _ ≤ Real.log (U/(B/n))/η := h
       _ = ((Real.log (U/B)/n + Real.log n/n)/η)*n := by
         rw [show U/(B/n) = (U/B)*n by
           field_simp, Real.log_mul (div_pos hU hB).ne' hn'.ne']; field_simp
       _ ≤ _ := mul_le_mul_of_nonneg_right hnε hn'.le

/-- If the perturbation dominates the structured rate, the first eigenvalue
forces c ≥ C/n. The logarithmic count then leaves a positive fraction of weak
directions. Both constants are uniform in the envelope. -/
theorem weakDirections_eventually_of_exponential_upper {dim : ℕ → ℕ}
    {spectra : (n : ℕ) → Set (Fin (dim n) → ℝ)} {c : ℕ → ℝ≥0} {σsq : ℝ≥0}
    {η H U R ν φlo : ℝ} (hη : 0 < η) (hH : 0 < H) (hU : 0 < U) (hR : 0 < R)
    (hσ : 0 < σsq) (hν : 1 ≤ ν) (hφlo : 0 < φlo)
    (haspect : ∀ᶠ n in atTop, φlo ≤ (dim n : ℝ) / n)
    (hnoise : ∀ᶠ n in atTop, (c n : ℝ) ≤ 1)
    (hspectra : ∀ᶠ n in atTop, ∀ d ∈ spectra n, HasExponentialSpectrum d η 0 U)
    (hheadLower : ∀ᶠ n in atTop, ∀ d ∈ spectra n, ∀ hp : 0 < dim n, H ≤ d ⟨0,hp⟩) :
    ∀ᶠ n in atTop, HasWeakDirectionBound n (spectra n) (c n) σsq ν R (φlo/2) := by
  let C := R^2*U^(ν-1)
  let B := (σsq:ℝ)/C
  have hσ' : 0 < (σsq:ℝ) := hσ
  have hC : 0 < C := by dsimp [C]; positivity
  have hB : 0 < B := div_pos hσ' hC
  have hhead := (tendsto_const_div_atTop_nhds_zero_nat (σsq:ℝ)).eventually_le_const
    (show 0 < R^2*H^(ν+1)/(H+1) by positivity)
  filter_upwards [haspect, hnoise, hspectra, hheadLower,
    exponential_count_at_inverse_sample hη hU hB (half_pos hφlo),
    hhead,eventually_gt_atTop (0:ℕ)] with n hp hc hs hfirst hcount hbudget hn
  intro d hd hdom
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hdim := (le_div_iff₀ hn').mp hp
  have hp' : 0 < dim n := by exact_mod_cast (mul_pos hφlo hn').trans_le hdim
  let i : Fin (dim n) := ⟨0,hp'⟩
  have hgap : H ≤ d i := hfirst d hd hp'
  have hactive : 1 ≤ eigenvalueCountAt d H := Finset.card_pos.mpr
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hgap⟩⟩
  have hstructured : (σsq:ℝ)/n ≤ classStructuredRate n {d} (c n) σsq ν R := by
    apply le_trans _ (structuredRateAt_le_classStructuredRate
      (Set.mem_singleton d) (c n) σsq ν R hH)
    change _ ≤ min _ ((σsq:ℝ)*eigenvalueCountAt d H/n)
    apply le_min
    · exact hbudget.trans (div_le_div_of_nonneg_left
        (by positivity) (add_pos_of_pos_of_nonneg hH (c n).val_nonneg)
        (by linarith))
    · apply div_le_div_of_nonneg_right _ hn'.le
      exact le_mul_of_one_le_right σsq.val_nonneg (by exact_mod_cast hactive)
  have hbound (j : Fin (dim n)) : 0 ≤ d j ∧ d j ≤ U :=
    ⟨by simpa using ((hs d hd) j).1,
     ((hs d hd) j).2.trans (mul_le_of_le_one_right hU.le (Real.exp_le_one_iff.mpr
       (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη.le) (Nat.cast_nonneg _))))⟩
  have hnoiseLower : B/(n:ℝ) ≤ (c n:ℝ) := by
    have h := (hstructured.trans hdom.le).trans (sourcePerturbationRate_le_linear d
      (c n) hν hU.le hbound)
    dsimp only [B]
    rw [div_right_comm,div_le_iff₀ hC,mul_comm]
    exact h
  have hsub : (Finset.univ.filter fun j => ¬ d j ≤ (c n:ℝ)) ⊆
      Finset.univ.filter fun j => B/n ≤ d j := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnoiseLower.trans
      (lt_of_not_ge (Finset.mem_filter.mp hj).2).le⟩
  have hstrong := (show ((Finset.univ.filter fun j => ¬ d j ≤ (c n:ℝ)).card :
    ℝ) ≤ eigenvalueCountAt d (B/n) by
    exact_mod_cast Finset.card_le_card hsub).trans (hcount d (hs d hd))
  have hsum := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun j => d j ≤ (c n:ℝ))
  rw [Finset.card_univ,Fintype.card_fin] at hsum
  have hreal := congrArg (fun k : ℕ => (k:ℝ)) hsum
  push_cast at hreal
  linarith only [hstrong,hreal,hdim]

/-- A two-sided exponential envelope supplies the required first eigenvalue
and upper tail bound. -/
theorem exponential_weakDirections_eventually {dim : ℕ → ℕ}
    {spectra : (n : ℕ) → Set (Fin (dim n) → ℝ)} {c : ℕ → ℝ≥0} {σsq : ℝ≥0}
    {η L U R ν φlo : ℝ} (hη : 0 < η) (hL : 0 < L) (hU : 0 < U) (hR : 0 < R)
    (hσ : 0 < σsq) (hν : 1 ≤ ν) (hφlo : 0 < φlo)
    (haspect : ∀ᶠ n in atTop, φlo ≤ (dim n : ℝ) / n)
    (hnoise : ∀ᶠ n in atTop, (c n : ℝ) ≤ 1)
    (hspectra : ∀ᶠ n in atTop, ∀ d ∈ spectra n, HasExponentialSpectrum d η L U) :
    ∀ᶠ n in atTop, HasWeakDirectionBound n (spectra n) (c n) σsq ν R (φlo/2) := by
  apply weakDirections_eventually_of_exponential_upper (H:=L*Real.exp (-η)) hη
    (mul_pos hL (Real.exp_pos _)) hU hR hσ hν hφlo haspect hnoise
  · filter_upwards [hspectra] with n hs d hd j
    exact ⟨by
      simpa using (mul_nonneg hL.le (Real.exp_pos _).le).trans ((hs d hd) j).1, ((hs d hd) j).2⟩
  · filter_upwards [hspectra] with n hs d hd hp
    simpa using ((hs d hd) ⟨0,hp⟩).1

end Papers.arxiv_2612_42617
