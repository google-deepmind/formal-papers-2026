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

public import Papers.arxiv_2612_42617.ResolventTraceRank
public import Papers.arxiv_2612_42617.CompanionTailNorm
public import Papers.arxiv_2612_42617.InstanceScaleControl

/-! # Companion trace comparisons on the indices requiring bulk spectral mass -/

@[expose] public section

open Filter Matrix
open scoped Topology NNReal Matrix.Norms.L2Operator

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- Two real positive semidefinite matrices whose difference has rank at most r
have normalized trace differences at most r/(nη) at height η and r/n at −1. -/
theorem companion_trace_bounds_of_rank {A B : Covariance n} (hA : A.PosSemidef)
    (hB : B.PosSemidef) {r : ℕ} (hr : (A - B).rank ≤ r) {z : ℂ} (hz : 0 < z.im) :
    ‖normalizedResolventTrace (A.map Complex.ofReal) z -
      normalizedResolventTrace (B.map Complex.ofReal) z‖ ≤ r/(n*z.im) ∧
    |normalizedResolventTrace A (-1) - normalizedResolventTrace B (-1)| ≤ r/n := by
  have hcomplex := (complex_rank_sub_le_real A B).trans hr
  have herm (C : Covariance n) (h : C.PosSemidef) : (C.map Complex.ofReal).IsHermitian :=
    h.isHermitian.map Complex.ofReal (by intro x; simp)
  exact ⟨(normalizedResolventTrace_rank_bound (herm A hA) (herm B hB) hz).trans
           (div_le_div_of_nonneg_right (by exact_mod_cast hcomplex) (by positivity)),
         (normalizedResolventTrace_neg_one_rank_bound hA hB).trans
           (div_le_div_of_nonneg_right (by exact_mod_cast hr) (Nat.cast_nonneg n))⟩

/-- Replacing arbitrary nonnegative weights on H uses only its cardinality. -/
theorem weightedCompanion_trace_bounds (X : Matrix (Fin n) (Fin p) ℝ) (u v : Fin p → ℝ)
    (hu : ∀ j, 0 ≤ u j) (hv : ∀ j, 0 ≤ v j) (H : Finset (Fin p))
    (hag : ∀ j ∉ H, u j = v j) {z : ℂ} (hz : 0 < z.im) :
    let A := weightedCompanion X u
    let B := weightedCompanion X v
    ‖normalizedResolventTrace (A.map Complex.ofReal) z -
      normalizedResolventTrace (B.map Complex.ofReal) z‖ ≤ H.card/(n*z.im) ∧
    |normalizedResolventTrace A (-1) - normalizedResolventTrace B (-1)| ≤ H.card/n :=
  companion_trace_bounds_of_rank (weightedCompanion_posSemidef X u hu)
    (weightedCompanion_posSemidef X v hv) (weightedCompanion_rank_sub_le X u v H hag) hz

/-- Uniform in the realized columns, their population weights, and the deleted
index. The tail uses the same data with the head omitted, as in the paper. -/
theorem leaveOneCompanion_tail_trace_bounds (X : Matrix (Fin n) (Fin p) ℝ) (γ : Fin p → ℝ)
    (H : Finset (Fin p)) (hγ : ∀ j, 0 ≤ γ j) (i : Fin p) {z : ℂ} (hz : 0 < z.im) :
    let A := leaveOneCompanion (sqrtWeightedColumns X γ) (n : ℝ)⁻¹ i
    let B := tailCompanion X (n : ℝ)⁻¹ γ H
    ‖normalizedResolventTrace (A.map Complex.ofReal) z -
      normalizedResolventTrace (B.map Complex.ofReal) z‖ ≤ ((H.card : ℝ)+1)/(n*z.im) ∧
    |normalizedResolventTrace A (-1) - normalizedResolventTrace B (-1)| ≤ ((H.card : ℝ)+1)/n := by
  have hB : (tailCompanion X (n : ℝ)⁻¹ γ H).PosSemidef :=
    weightedCompanion_posSemidef X _ (fun j => by split_ifs <;> positivity [hγ j])
  simpa only [Nat.cast_add, Nat.cast_one] using companion_trace_bounds_of_rank
    (leaveOneCompanion_posSemidef _ (by positivity : 0 ≤ (n : ℝ)⁻¹) i) hB
    (leaveOneCompanion_rank_sub_tail_le X (n : ℝ)⁻¹ γ H hγ i) hz

/-- The exceptional columns in the paper use a strict threshold. -/
noncomputable def instanceExceptionalColumns (d : Fin p → ℝ) (c t : ℝ) : Finset (Fin p) :=
  Finset.univ.filter fun j => t^(1/8 : ℝ)*c < d j

theorem instanceExceptionalColumns_card_le (d : Fin p → ℝ) (c t : ℝ) :
    (instanceExceptionalColumns d c t).card ≤ eigenvalueCountAt d (t^(1/8 : ℝ)*c) := by
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.le⟩

/-- The rank error, including deletion of one extra column and ties at the
threshold, is negligible along the bulk indices of the scale lemma. -/
theorem instanceExceptionalColumns_succ_div_tendsto_zero {p : ℕ → ℕ}
    {d : (n : ℕ) → Fin (p n) → ℝ} {θ : (n : ℕ) → Feature (p n)} {c : ℕ → ℝ≥0}
    {t : ℕ → ℝ} {ν : ℝ} (hsc : InstancePerturbationScaleControl d θ c t ν) :
    Tendsto (fun n => (((instanceExceptionalColumns (d n) (c n) (t n)).card : ℝ)+1)/n)
      (atTop ⊓ 𝓟 (instanceBulkIndices d c t)) (𝓝 0) := by
  have hhead : Tendsto (fun n => ((instanceExceptionalColumns (d n) (c n) (t n)).card : ℝ)/n)
      (atTop ⊓ 𝓟 (instanceBulkIndices d c t)) (𝓝 0) := by
    refine squeeze_zero (fun _ => by positivity) (fun n => ?_) hsc.bulkCount
    have h := instanceExceptionalColumns_card_le (d n) (c n) (t n)
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg n)
  simpa only [add_div, zero_add] using
    hhead.add (tendsto_one_div_atTop_nhds_zero_nat.mono_left inf_le_left)

/-- The same eventual threshold works for every design realization and every
deleted column at both resolvent parameters. The Gaussian distribution enters
only in the subsequent analysis of the nearly isotropic tail. -/
theorem instanceBulk_eventually_leaveOne_tail_trace_close {p : ℕ → ℕ}
    {d : (n : ℕ) → Fin (p n) → ℝ} {θ : (n : ℕ) → Feature (p n)} {c : ℕ → ℝ≥0}
    {t : ℕ → ℝ} {ν : ℝ} (hsc : InstancePerturbationScaleControl d θ c t ν)
    (hd : ∀ᶠ n in atTop, ∀ j, 0 ≤ d n j) {z : ℂ} (hz : 0 < z.im) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop ⊓ 𝓟 (instanceBulkIndices d c t),
      let γ := fun j => 1+d n j/(c n : ℝ)
      let H := instanceExceptionalColumns (d n) (c n) (t n)
      ∀ (X : Matrix (Fin n) (Fin (p n)) ℝ) (i : Fin (p n)),
        let A := leaveOneCompanion (sqrtWeightedColumns X γ) (n : ℝ)⁻¹ i
        let B := tailCompanion X (n : ℝ)⁻¹ γ H
        ‖normalizedResolventTrace (A.map Complex.ofReal) z -
          normalizedResolventTrace (B.map Complex.ofReal) z‖ ≤ ε ∧
        |normalizedResolventTrace A (-1) - normalizedResolventTrace B (-1)| ≤ ε := by
  have h := instanceExceptionalColumns_succ_div_tendsto_zero hsc
  filter_upwards [h.eventually_le_const hε, h.eventually_le_const (mul_pos hε hz),
    hd.filter_mono inf_le_left] with n h₁ hη hdn
  intro γ H X i
  obtain ⟨hcplx, hreal⟩ := leaveOneCompanion_tail_trace_bounds X γ H
    (fun j => by dsimp [γ]; positivity [hdn j]) i hz
  exact ⟨hcplx.trans (by rw [← div_div]; exact (div_le_iff₀ hz).mpr hη), hreal.trans h₁⟩

/-- Full pathwise reduction from the leave-one-column companion to the ordinary
unweighted tail companion. Exceptional weights have no magnitude constraint. -/
theorem leaveOneCompanion_unweightedTail_trace_bounds (X : Matrix (Fin n) (Fin p) ℝ)
    (γ : Fin p → ℝ) (H : Finset (Fin p)) (hγ : ∀ j, 0 ≤ γ j) {δ : ℝ} (hδ : 0 ≤ δ)
    (htail : ∀ j ∉ H, 1 ≤ γ j ∧ γ j ≤ 1 + δ) (i : Fin p) {z : ℂ} (hz : 0 < z.im) :
    let A := leaveOneCompanion (sqrtWeightedColumns X γ) (n : ℝ)⁻¹ i
    let W := tailCompanion X (n : ℝ)⁻¹ (fun _ => 1) H
    ‖normalizedResolventTrace (A.map Complex.ofReal) z -
      normalizedResolventTrace (W.map Complex.ofReal) z‖ ≤
        ((H.card : ℝ)+1)/(n*z.im) + δ*‖W‖/z.im^2 ∧
    |normalizedResolventTrace A (-1) - normalizedResolventTrace W (-1)| ≤
        ((H.card : ℝ)+1)/n + δ*‖W‖ := by
  intro A W
  let B := tailCompanion X (n : ℝ)⁻¹ γ H
  have hn : 0 ≤ (n : ℝ)⁻¹ := by positivity
  have hB : B.PosSemidef := weightedCompanion_posSemidef X _
    (fun j => by split_ifs <;> positivity [hγ j])
  have hW : W.PosSemidef := weightedCompanion_posSemidef X _ (fun j => by split_ifs <;> positivity)
  have herm (C : Covariance n) (h : C.PosSemidef) : (C.map Complex.ofReal).IsHermitian :=
    h.isHermitian.map Complex.ofReal (by intro x; simp)
  obtain ⟨h₁, h₂⟩ := leaveOneCompanion_tail_trace_bounds X γ H hγ i hz
  have h₃ := (normalizedResolventTrace_opNorm_bound (herm B hB) (herm W hW) hz).trans
    (div_le_div_of_nonneg_right (tailCompanion_sub_complex_opNorm_le
      X hn hδ γ H htail) (sq_nonneg _))
  have h₄ := (normalizedResolventTrace_neg_one_opNorm_bound hB hW).trans
    (tailCompanion_sub_opNorm_le X hn hδ γ H htail)
  exact ⟨(norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ h₃),
    (abs_sub_le _ _ _).trans (add_le_add h₂ h₄)⟩

/-- Off the strict head, the paper's population weight is at most 1+t^(1/8),
including at an eigenvalue exactly equal to the threshold. -/
theorem instance_tail_weights_le (d : Fin p → ℝ) (hd : ∀ j, 0 ≤ d j) {c : ℝ} (hc : 0 < c)
    (t : ℝ) (j : Fin p) (hj : j ∉ instanceExceptionalColumns d c t) :
    1 ≤ 1+d j/c ∧ 1+d j/c ≤ 1+t^(1/8 : ℝ) := by
  have h : d j ≤ t^(1/8 : ℝ)*c := by
    apply le_of_not_gt
    intro hlt
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
  exact ⟨le_add_of_nonneg_right (div_nonneg (hd j) hc.le),
    add_le_add_right ((div_le_iff₀ hc).2 h) 1⟩

end Papers.arxiv_2612_42617
