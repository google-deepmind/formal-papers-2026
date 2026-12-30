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

public import Papers.arxiv_2612_42617.CompanionTraceComparison
public import Papers.arxiv_2612_42617.CompanionGaussianTail

/-! # Reduction to the ordinary Gaussian companion trace -/

@[expose] public section

open Filter Matrix MeasureTheory
open scoped Topology NNReal ENNReal Matrix.Norms.L2Operator

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- The companion Gram matrix with unit population weights and all p columns. -/
noncomputable def isotropicCompanion (X : Matrix (Fin n) (Fin p) ℝ) : Covariance n :=
  (n : ℝ)⁻¹ • (X * Xᵀ)

theorem unitTail_empty_eq_isotropicCompanion (X : Matrix (Fin n) (Fin p) ℝ) :
    tailCompanion X (n : ℝ)⁻¹ (fun _ => 1) ∅ = isotropicCompanion X := by
  rw [tailCompanion_one_eq_mask]
  simp [isotropicCompanion, tailMask]

/-- Direct comparison to the full isotropic Gram matrix. Replace the exceptional
weights by one on the common data and then apply the uniform small-weight bound.
The total rank cost counts each exceptional coordinate once. -/
theorem leaveOneCompanion_isotropic_trace_bounds (X : Matrix (Fin n) (Fin p) ℝ)
    (γ : Fin p → ℝ) (H : Finset (Fin p)) (hγ : ∀ j, 0 ≤ γ j) {δ : ℝ} (hδ : 0 ≤ δ)
    (htail : ∀ j ∉ H, 1 ≤ γ j ∧ γ j ≤ 1 + δ) (i : Fin p) {z : ℂ} (hz : 0 < z.im) :
    let A := leaveOneCompanion (sqrtWeightedColumns X γ) (n : ℝ)⁻¹ i
    let W := isotropicCompanion X
    ‖normalizedResolventTrace (A.map Complex.ofReal) z -
      normalizedResolventTrace (W.map Complex.ofReal) z‖ ≤
        ((H.card : ℝ)+1)/(n*z.im) + δ*‖W‖/z.im^2 ∧
      |normalizedResolventTrace A (-1) - normalizedResolventTrace W (-1)| ≤
        ((H.card : ℝ)+1)/n + δ*‖W‖ := by
  intro A W
  let γ' := fun j => if j ∈ H then 1 else γ j
  let B := leaveOneCompanion (sqrtWeightedColumns X γ') (n : ℝ)⁻¹ i
  have hγ' (j) : 1 ≤ γ' j ∧ γ' j ≤ 1+δ := by
    by_cases hj : j ∈ H
    · simpa [γ', hj] using hδ
    · simpa [γ', hj] using htail j hj
  have hpos (j) : 0 ≤ γ' j := zero_le_one.trans (hγ' j).1
  have hrank : (A-B).rank ≤ H.card := by
    dsimp only [A, B]
    rw [leaveOneCompanion_eq_weighted, leaveOneCompanion_eq_weighted,
      weightedCompanion_sqrtWeightedColumns _ _ _ hγ,
        weightedCompanion_sqrtWeightedColumns _ _ _ hpos]
    exact weightedCompanion_rank_sub_le _ _ _ H (fun j hj => by simp [γ', hj])
  have hA : A.PosSemidef := leaveOneCompanion_posSemidef _ (by positivity) i
  have hB : B.PosSemidef := leaveOneCompanion_posSemidef _ (by positivity) i
  obtain ⟨h₁, h₂⟩ := companion_trace_bounds_of_rank hA hB hrank hz
  have hsmall := leaveOneCompanion_unweightedTail_trace_bounds X γ'
    ∅ hpos hδ (fun j _ => hγ' j) i hz
  simp only [Finset.card_empty, Nat.cast_zero, zero_add,
    unitTail_empty_eq_isotropicCompanion] at hsmall
  constructor
  · refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h₁ hsmall.1).trans_eq ?_)
    dsimp [W]
    ring
  · refine (abs_sub_le _ _ _).trans ((add_le_add h₂ hsmall.2).trans_eq ?_)
    dsimp [W]
    ring

/-- A single bound on the ordinary companion norm controls all deleted columns
at once. No distributional hypothesis is needed for this implication. -/
theorem instanceBulk_isotropic_trace_close_on_norm {p : ℕ → ℕ}
    {d : (n : ℕ) → Fin (p n) → ℝ} {θ : (n : ℕ) → Feature (p n)} {c : ℕ → ℝ≥0}
    {t : ℕ → ℝ} {ν : ℝ} (hsc : InstancePerturbationScaleControl d θ c t ν)
    (hlim : Tendsto t atTop (𝓝 0)) (ht : ∀ᶠ n in atTop, 0 < t n)
    (hd : ∀ᶠ n in atTop, ∀ j, 0 ≤ d n j) (K : ℝ)
    {z : ℂ} (hz : 0 < z.im) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop ⊓ 𝓟 (instanceBulkIndices d c t),
      let γ := fun j => 1 + d n j/(c n : ℝ)
      ∀ (Z : Matrix (Fin n) (Fin (p n)) ℝ), ‖isotropicCompanion Z‖ ≤ K →
        ∀ i : Fin (p n),
          let A := leaveOneCompanion (sqrtWeightedColumns Z γ) (n : ℝ)⁻¹ i
          let W := isotropicCompanion Z
          ‖normalizedResolventTrace (A.map Complex.ofReal) z -
            normalizedResolventTrace (W.map Complex.ofReal) z‖ ≤ ε ∧
          |normalizedResolventTrace A (-1) - normalizedResolventTrace W (-1)| ≤ ε := by
  let H n := instanceExceptionalColumns (d n) (c n) (t n)
  let F := atTop ⊓ 𝓟 (instanceBulkIndices d c t)
  have hr : Tendsto (fun n => (((H n).card : ℝ)+1)/n) F (𝓝 0) :=
    instanceExceptionalColumns_succ_div_tendsto_zero hsc
  have hδ : Tendsto (fun n => (t n)^(1/8 : ℝ)*K) F (𝓝 0) := by
    simpa using ((hlim.rpow_const_nhds_zero (by norm_num : 0 < (1/8 : ℝ))).mul_const K).mono_left
      (show F ≤ atTop from inf_le_left)
  have hreal : Tendsto (fun n => (((H n).card : ℝ)+1)/n + (t n)^(1/8 : ℝ)*K) F (𝓝 0) := by
    simpa using hr.add hδ
  have hcplx : Tendsto (fun n => (((H n).card : ℝ)+1)/(n*z.im) + (t n)^(1/8 : ℝ)*K/z.im^2)
      F (𝓝 0) := by
    simpa only [zero_div, zero_add, div_div] using (hr.div_const z.im).add (hδ.div_const (z.im^2))
  have hmem : ∀ᶠ n in F, n ∈ instanceBulkIndices d c t :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)
  filter_upwards [hcplx.eventually_le_const hε, hreal.eventually_le_const hε, hmem,
    ht.filter_mono inf_le_left, hd.filter_mono inf_le_left] with n h₁ h₂ hbulk htn hdn
  intro γ Z hcap i
  have hpwr : 0 ≤ (t n)^(1/8 : ℝ) := Real.rpow_nonneg htn.le _
  have htail := instance_tail_weights_le (d n) hdn (show 0 < (c n : ℝ) from hbulk.1) (t n)
  obtain ⟨ha, hb⟩ := leaveOneCompanion_isotropic_trace_bounds Z γ (H n)
    (fun j => by dsimp [γ]; positivity [hdn j]) hpwr htail i hz
  have hbudget := mul_le_mul_of_nonneg_left hcap hpwr
  exact ⟨ha.trans ((add_le_add_right (div_le_div_of_nonneg_right hbudget
    (sq_nonneg _)) _).trans h₁),
    hb.trans ((add_le_add_right hbudget _).trans h₂)⟩

/-- On bulk indices, the normalized traces of *all* weighted deleted matrices
are close to the trace of the ordinary full companion on the same standardized
Gaussian draw. The event is simultaneous in the deleted column and in these two
parameters. The imaginary part and positive tolerance are fixed before n. -/
theorem gaussian_bulk_leaveOne_isotropic_trace_probability {p : ℕ → ℕ}
    {d : (n : ℕ) → Fin (p n) → ℝ} {θ : (n : ℕ) → Feature (p n)} {c : ℕ → ℝ≥0}
    {t : ℕ → ℝ} {ν φ : ℝ} (hsc : InstancePerturbationScaleControl d θ c t ν)
    (hlim : Tendsto t atTop (𝓝 0)) (ht : ∀ᶠ n in atTop, 0 < t n)
    (hd : ∀ᶠ n in atTop, ∀ j, 0 ≤ d n j) (haspect : ∀ᶠ n in atTop, (p n : ℝ) / n ≤ φ)
    {z : ℂ} (hz : 0 < z.im) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop ⊓ 𝓟 (instanceBulkIndices d c t),
      let γ := fun j => 1 + d n j/(c n : ℝ)
      gaussianRows n (1 : Covariance (p n)) {X | ∃ i : Fin (p n),
        let Z := designMatrix X
        let A := leaveOneCompanion (sqrtWeightedColumns Z γ) (n : ℝ)⁻¹ i
        let W := isotropicCompanion Z
        ε < ‖normalizedResolventTrace (A.map Complex.ofReal) z -
          normalizedResolventTrace (W.map Complex.ofReal) z‖ ∨
        ε < |normalizedResolventTrace A (-1) - normalizedResolventTrace W (-1)|} ≤
        ENNReal.ofReal (Real.exp (-(n : ℝ))) := by
  let K := 26 + 72*φ
  have hclose := instanceBulk_isotropic_trace_close_on_norm hsc hlim ht hd K hz hε
  filter_upwards [hclose, (eventually_gt_atTop 0).filter_mono inf_le_left,
    haspect.filter_mono inf_le_left] with n hclose hn hp
  intro γ
  have hE := gaussianRows_tailCompanion_exponential_tail hn hp (K :=
    K) le_rfl (∅ : Finset (Fin (p n)))
  simp only [unitTail_empty_eq_isotropicCompanion] at hE
  refine (measure_mono ?_).trans hE
  rintro X ⟨i, hbad⟩
  change K ≤ ‖isotropicCompanion (designMatrix X)‖
  by_contra! hnorm
  have h := hclose (designMatrix X) hnorm.le i
  exact hbad.elim (not_lt_of_ge h.1) (not_lt_of_ge h.2)

/-- At −1 the deleted companion traces have a common explicit positive lower
bound outside one exponentially rare event. This step uses only the ordinary
Gram norm cutoff and does not require a Marchenko–Pastur limit. -/
theorem gaussian_bulk_leaveOne_negative_trace_lower {p : ℕ → ℕ}
    {d : (n : ℕ) → Fin (p n) → ℝ} {θ : (n : ℕ) → Feature (p n)} {c : ℕ → ℝ≥0}
    {t : ℕ → ℝ} {ν φ : ℝ} (hsc : InstancePerturbationScaleControl d θ c t ν)
    (hlim : Tendsto t atTop (𝓝 0)) (ht : ∀ᶠ n in atTop, 0 < t n)
    (hd : ∀ᶠ n in atTop, ∀ j, 0 ≤ d n j) (haspect : ∀ᶠ n in atTop, (p n : ℝ) / n ≤ φ) :
    ∀ᶠ n in atTop ⊓ 𝓟 (instanceBulkIndices d c t),
      let γ := fun j => 1 + d n j/(c n : ℝ)
      gaussianRows n (1 : Covariance (p n)) {X | ∃ i : Fin (p n),
        normalizedResolventTrace (leaveOneCompanion (sqrtWeightedColumns (designMatrix X) γ)
          (n : ℝ)⁻¹ i) (-1) < (1/(1+(26+72*φ)))/2} ≤ ENNReal.ofReal (Real.exp (-(n : ℝ))) := by
  let K := 26 + 72*φ
  have hφ : 0 ≤ φ := by
    obtain ⟨n, hn⟩ := haspect.exists
    exact (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans hn
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hclose := instanceBulk_isotropic_trace_close_on_norm hsc hlim ht hd K
    (z := Complex.I) (by simp) (show 0 < (1/(1+K))/2 by positivity)
  filter_upwards [hclose, (eventually_gt_atTop 0).filter_mono inf_le_left,
    haspect.filter_mono inf_le_left] with n hclose hn hp
  intro γ
  have hE := gaussianRows_tailCompanion_exponential_tail hn hp (K :=
    K) le_rfl (∅ : Finset (Fin (p n)))
  simp only [unitTail_empty_eq_isotropicCompanion] at hE
  refine (measure_mono ?_).trans hE
  rintro X ⟨i, hbad⟩
  let Z := designMatrix X
  let W := isotropicCompanion Z
  change K ≤ ‖W‖
  by_contra! hnorm
  have hW : W.PosSemidef := by
    change (isotropicCompanion Z).PosSemidef
    rw [← unitTail_empty_eq_isotropicCompanion]
    exact weightedCompanion_posSemidef Z _ (fun j => by simp)
  have hfloor : 1/(1+K) ≤ normalizedResolventTrace W (-1) := by
    simpa only [normalizedResolventTrace_neg_one] using
      normalizedTrace_inv_add_one_lower hn hW hK hnorm.le
  have hnear := (abs_le.mp (hclose Z hnorm.le i).2).1
  change normalizedResolventTrace (leaveOneCompanion (sqrtWeightedColumns Z γ)
    (n : ℝ)⁻¹ i) (-1) < (1/(1+K))/2 at hbad
  linarith only [hbad, hnear, hfloor]

end Papers.arxiv_2612_42617
