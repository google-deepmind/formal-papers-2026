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

public import Papers.arxiv_2612_42617.GaussianDecayInstanceSum
public import Papers.arxiv_2612_42617.GaussianDecayInstanceProfileRank

/-! # The closed Gaussian-decay fixed-instance measurement profile -/

@[expose] public section

open scoped NNReal

namespace Papers.arxiv_2612_42617

/-- The spectral sum is always at most a constant times the variance.
When the cutoff rank fits, the upper profile holds throughout, and its lower
bound uses the specified spectrum's comparable eigenvalue only below ν=2. -/
theorem gaussianDecay_instance_measurement_profile {η ν L U a b : ℝ}
    (hη : 0 < η) (hν : 1 < ν) (hL : 0 < L) (hLU : L ≤ U) (ha : 0 < a) (hb : 0 < b) :
    ∃ l u : ℝ, 0<l ∧ 0<u ∧ ∀ {p : ℕ}, 0<p → ∀ d : Fin p → ℝ,
      HasGaussianDecaySpectrum d η L U → ∀ c : ℝ≥0, (c:ℝ) ≤ Real.exp (-η) →
      let P := gaussianDecayInstanceNoiseProfile ν c
      let N := instancePerturbationSpectrum d ν c
      0≤N ∧ N≤u*(c:ℝ) ∧ (Real.sqrt (Real.log (1/(c:ℝ))/η)≤p →
        N≤u*P ∧ ((ν<2 → ∃ i, a*(c:ℝ)≤d i ∧ d i≤b*(c:ℝ)) → l*P≤N)) := by
  obtain ⟨A,B,hA,hB,hsum⟩ := gaussianDecay_instance_sum_bounds hη hν hL hLU
  obtain ⟨T,hT,hpivot⟩ := gaussianDecay_instance_aligned_lower hη hν hL hLU ha hb
  obtain ⟨C,hC,hrank⟩ := gaussianDecay_instance_rank_factors hη
  obtain ⟨K,hK,hindex⟩ := gaussianDecay_instance_pivot_index hη ha (hL.trans_le hLU)
  let l := min (T/K) (min (A/C) A)
  let J := B*max C 1
  let E := Real.exp 1+2
  let u := J*E
  have hE : 1≤E := by dsimp [E]; linarith [Real.exp_pos 1]
  have hJ : 0<J := mul_pos hB (lt_max_of_lt_right zero_lt_one)
  have hJu : J≤u := le_mul_of_one_le_right hJ.le hE
  have hBJ : B≤J := le_mul_of_one_le_right hB.le (le_max_right ..)
  have hBC : B*C≤J := mul_le_mul_of_nonneg_left (le_max_left ..) hB.le
  have hlC : l ≤ A/C := (min_le_right ..).trans (min_le_left ..)
  have hlA : l ≤ A := (min_le_right ..).trans (min_le_right ..)
  refine ⟨l,u,lt_min (div_pos hT hK) (lt_min (div_pos hA hC) hA),hJ.trans_le hJu,?_⟩
  intro p hp d hd c hsmall P N
  rcases eq_zero_or_pos c with rfl | hc
  · simp [N, P, instancePerturbationSpectrum, gaussianDecayInstanceNoiseProfile,
      Real.zero_rpow (by linarith : ν≠0)]
  have hc' : 0<(c:ℝ) := hc
  have hc₁ := hsmall.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hη.le))
  let z := Real.log (1/(c:ℝ))
  let y := Real.sqrt (z/η)
  let m := min p ⌊y⌋₊
  have hz : 0≤z := Real.log_nonneg ((one_le_div hc').mpr hc₁)
  have Dpos : 0 < Real.sqrt (1+z) := Real.sqrt_pos.mpr (by linarith)
  have hN : 0≤N := by
    dsimp [N,instancePerturbationSpectrum]
    exact Finset.sum_nonneg fun i _ => by
      positivity [(hd i).1.trans' (mul_pos hL (Real.exp_pos _)).le]
  have hP := gaussianDecayInstanceNoiseProfile_bounds hν c.val_nonneg hc₁
  have hP₀ : 0≤P := hP.1
  have hlin (h : N ≤ J*P) : N ≤ u*(c:ℝ) := by
    exact (h.trans (mul_le_mul_of_nonneg_left hP.2 hJ.le)).trans_eq (mul_assoc ..).symm
  have hupp (h : N≤J*P) : N≤u*P := h.trans (mul_le_mul_of_nonneg_right hJu hP₀)
  have hf := hrank hp hc' hsmall
  have hf₁ : 1≤(m:ℝ) := hf.1
  have hm : 0<(m:ℝ) := zero_lt_one.trans_le hf₁
  have hr := hsum hp d hd c hc hsmall
  by_cases rough : ν<2
  · have heq : P = (c:ℝ)^ν/Real.sqrt (1+z) := by simp [P,gaussianDecayInstanceNoiseProfile,rough,z]
    have hraw : N ≤ B*((c:ℝ)^ν/m) := hr.1 rough
    have hνc := Real.rpow_nonneg c.val_nonneg ν
    have hpow : (c:ℝ)^ν ≤ (c:ℝ) := by simpa using Real.rpow_le_rpow_of_exponent_ge hc' hc₁ hν.le
    refine ⟨hN,hraw.trans (mul_le_mul ((hBJ.trans hJu)) ((div_le_self hνc hf₁).trans hpow)
      (div_nonneg hνc hm.le) (hJ.trans_le hJu).le),?_⟩
    intro fit
    have hD : Real.sqrt (1+z) ≤ C*(m:ℝ) := (hf.2.2 fit).1
    have hu' : (c:ℝ)^ν/m ≤ C*P := by
      rw [heq,mul_div_assoc',div_le_div_iff₀ hm Dpos]
      calc (c:ℝ)^ν*_ ≤ (c:ℝ)^ν*(C*(m:ℝ)) := mul_le_mul_of_nonneg_left hD hνc
           _ = (C*(c:ℝ)^ν)*(m:ℝ) := by ac_rfl
    refine ⟨hupp ((hraw.trans (mul_le_mul_of_nonneg_left hu' hB.le)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hBC hP₀)),?_⟩
    intro pivot
    obtain ⟨i,hi,hj⟩ := pivot rough
    have hv := hpivot d hd c hc i hi hj
    have hiK := hindex hd hc' hc₁ i hi
    let j := ((i.val+1:ℕ):ℝ)
    have hj₀ : 0<j := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hDiv : (1/K)*P ≤ (c:ℝ)^ν/j := by
      rw [heq,one_div,mul_div_assoc',div_le_div_iff₀ Dpos hj₀]
      dsimp only [j] at *
      calc (K⁻¹*(c:ℝ)^ν)*_ ≤ (K⁻¹*(c:ℝ)^ν)*(K*Real.sqrt (1+z)) :=
              mul_le_mul_of_nonneg_left hiK (mul_nonneg (inv_nonneg.mpr hK.le) hνc)
           _ = _ := by field_simp
    calc l*P ≤ (T/K)*P := mul_le_mul_of_nonneg_right (min_le_left ..) hP₀
         _ = T*((1/K)*P) := by ring
         _ ≤ _ := (mul_le_mul_of_nonneg_left hDiv hT.le).trans hv
  by_cases crit : ν=2
  · have heq : P = (c:ℝ)^2*Real.log (Real.exp 1+z) := by
      simp [P, gaussianDecayInstanceNoiseProfile, crit, z]
    have hraw := hr.2.1 crit
    have hcrit : N ≤ J*P := by
      apply hraw.2.trans
      calc B*((c:ℝ)^2*(1+Real.log m)) ≤ B*((c:ℝ)^2*(C*Real.log (Real.exp 1+z))) :=
               mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf.2.1 (sq_nonneg _)) hB.le
           _ = B*C*P := by rw [heq]; ring
           _ ≤ _ := mul_le_mul_of_nonneg_right hBC hP₀
    refine ⟨hN,hlin hcrit,fun fit => ⟨hupp hcrit,fun _ => ?_⟩⟩
    calc l*P ≤ A/C*P := mul_le_mul_of_nonneg_right hlC hP₀
         _ ≤ A/C*((c:ℝ)^2*(C*(1+Real.log m))) := by rw [heq]; gcongr; exact (hf.2.2 fit).2
         _ = A*((c:ℝ)^2*(1+Real.log m)) := by field_simp
         _ ≤ _ := hraw.1
  · have heq : P = (c:ℝ)^2 := by simp [P,gaussianDecayInstanceNoiseProfile,rough,crit]
    have hraw := hr.2.2 (lt_of_le_of_ne (le_of_not_gt rough) (Ne.symm crit))
    rw [← heq] at hraw
    have hs := hraw.2.trans (mul_le_mul_of_nonneg_right hBJ hP₀)
    exact ⟨hN,hlin hs,fun _ => ⟨hupp hs,fun _ => (mul_le_mul_of_nonneg_right hlA hP₀).trans hraw.1⟩⟩

end Papers.arxiv_2612_42617
