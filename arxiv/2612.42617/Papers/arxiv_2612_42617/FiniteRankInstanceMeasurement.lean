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

public import Papers.arxiv_2612_42617.InstanceSource

/-! # The fixed-signal measurement term for a gapped positive spectrum -/

@[expose] public section

open scoped NNReal

namespace Papers.arxiv_2612_42617

/-- On a nonempty positive spectrum in a fixed band, the measurement contribution
is comparable to the square of the measurement variance. The lower source condition
is summed over all positive eigenvalues, so the constants do not depend on rank. -/
theorem finiteRank_instancePerturbation_bounds {p : ℕ} {d : Fin p → ℝ} {θ : Feature p}
    {ν ℓ H B a D : ℝ} (c : ℝ≥0) (ha : 0 < a)
    (hd : ∀ i, d i = 0 ∨ a ≤ d i ∧ d i ≤ D) (hne : ∃ i, 0 < d i)
    (hs : TwoSidedInstanceSource d θ ν ℓ H B) (hc : (c : ℝ) ≤ 1) :
    (ℓ*a^(ν+1)/(D+1)^3)*(c : ℝ)^2 ≤ instancePerturbationRate d θ c ∧
      instancePerturbationRate d θ c ≤ (B^2/a)*(c : ℝ)^2 := by
  have hd₀ (i) : 0 ≤ d i := (hd i).elim (fun h => h.ge) (fun h => ha.le.trans h.1)
  have hν : 0 ≤ ν+1 := by linarith [hs.smoothness]
  constructor
  · let T := Finset.univ.filter fun i => 0 < d i
    let v := (c : ℝ)^2 * a^(ν+1) / (D+1)^3
    let S := fun i => (c : ℝ)^2 * (d i)^(ν+1) / ((d i+c)^3 * eigenvalueCountAt d (d i))
    have hr : 0 < (T.card : ℝ) := by
      obtain ⟨i, hi⟩ := hne
      exact_mod_cast (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩ :
        0 < T.card)
    have hterm {i : Fin p} (hi : i ∈ T) : v / T.card ≤ S i := by
      have hpos := (Finset.mem_filter.mp hi).2
      obtain ⟨hai, hiD⟩ := (hd i).resolve_left hpos.ne'
      have hcount : 0 < eigenvalueCountAt d (d i) := Finset.card_pos.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
      have hle : eigenvalueCountAt d (d i) ≤ T.card :=
        Finset.card_le_card (Finset.monotone_filter_right _ fun j _ hj => hpos.trans_le hj)
      have hden : d i + (c : ℝ) ≤ D+1 := add_le_add hiD hc
      have hD : 0 < D+1 := (add_pos_of_pos_of_nonneg hpos c.val_nonneg).trans_le hden
      dsimp only [v, S]
      rw [div_div]
      exact div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha.le hai hν) (sq_nonneg _))
        (mul_pos (pow_pos (add_pos_of_pos_of_nonneg hpos c.val_nonneg) _)
          (by exact_mod_cast hcount))
        (mul_le_mul (pow_le_pow_left₀ (add_nonneg hpos.le c.val_nonneg) hden _)
          (by exact_mod_cast hle) (by positivity) (by positivity))
    have hv : v ≤ instancePerturbationSpectrum d ν c := calc
      v = ∑ _i ∈ T, v / T.card := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        field_simp
      _ ≤ ∑ i ∈ T, S i := Finset.sum_le_sum fun _ hi => hterm hi
      _ ≤ ∑ i, S i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
        intro i _ _
        dsimp [S]
        positivity [hd₀ i])
      _ = _ := rfl
    calc
      _ = ℓ * v := by dsimp [v]; ring
      _ ≤ ℓ * instancePerturbationSpectrum d ν c := mul_le_mul_of_nonneg_left hv hs.positiveLower.le
      _ ≤ _ := (instancePerturbationRate_bounds hd₀ hs c).1
  · calc
      instancePerturbationRate d θ c ≤ ((c : ℝ)^2/a)*‖θ‖^2 := by
        rw [instancePerturbationRate, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        rcases hd i with hz | ⟨hai, _⟩
        · simp [hz, mul_nonneg (div_nonneg (sq_nonneg _) ha.le) (sq_nonneg _)]
        have hi := ha.trans_le hai
        have hden := add_pos_of_pos_of_nonneg hi c.val_nonneg
        have hfactor : a*(d i)^2 ≤ (d i+c)^3 := by
          rw [pow_succ (d i+(c:ℝ)) 2, mul_comm ((d i+(c:ℝ))^2)]
          exact mul_le_mul (hai.trans (le_add_of_nonneg_right c.val_nonneg))
            (pow_le_pow_left₀ hi.le (le_add_of_nonneg_right c.val_nonneg) 2) (sq_nonneg _) hden.le
        calc
          _ = (((c : ℝ)^2/a)*(θ i)^2) * ((a*(d i)^2)/(d i+c)^3) := by
            field_simp [ha.ne', hden.ne']
          _ ≤ _ := mul_le_of_le_one_right (by positivity)
            ((div_le_one (pow_pos hden 3)).mpr hfactor)
      _ ≤ ((c : ℝ)^2/a)*B^2 := by gcongr; exact hs.norm_lt.le
      _ = _ := by ring

end Papers.arxiv_2612_42617
