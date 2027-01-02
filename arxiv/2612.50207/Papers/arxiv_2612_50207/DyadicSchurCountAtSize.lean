/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.AveragedLocalLawAtSize
public import Papers.arxiv_2612_50207.EdgeDyadicGrid
public import Papers.arxiv_2612_50207.SchurLocalLawCount
public import Papers.arxiv_2612_50207.FiniteGridLocalLaw
import Mathlib.Tactic

/-! # Dyadic counts for arbitrary diverging sample sizes -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter MeasureTheory Set
open scoped Topology

/-- The simultaneous count at the original divisor `N n`. The argument uses the
one-width law with exponent ε/2, leaving room to absorb its constant into N^ε. -/
theorem signedSampleSchur_dyadic_count_atSize {N p q r : ℕ → ℕ}
    (hn : ∀ n, 0 < N n) (hN : Tendsto N atTop atTop)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, Ω n → Matrix (Fin (r n)) (Fin (p n)) ℝ)
    (Y : ∀ n, Ω n → Matrix (Fin (r n)) (Fin (q n)) ℝ)
    (x y : ℕ → ℝ) (e : ∀ n, Ω n → ℝ) (m₀ : ∀ n, Ω n → ℝ → ℂ)
    (G : ∀ n, Set (Ω n)) (hG : Tendsto (fun n ↦ (P n).real (G n)ᶜ) atTop (𝓝 0))
    {η : ℕ → ℝ} {R₀ a C A Γ : ℝ} (hη : ∀ n, 0 < η n) (hR₀ : ∀ n, η n ≤ R₀)
    (ha : 0 < a) (hC : 0 < C) (hA : 0 ≤ A) (hΓ : 0 ≤ Γ)
    (hscale : ∀ᶠ n : ℕ in atTop, (N n:ℝ)^(-1+a) ≤ C*η n)
    (hdim : ∀ᶠ n in atTop, 0 < p n ∧ (p n : ℝ) ≤ Γ*N n)
    (hsqrt : ∀ᶠ n in atTop, ∀ ω ∈ G n, ∀ w : ℝ, (N n:ℝ)^(-1+a) ≤ w → w ≤ C*R₀ →
      (m₀ n ω w).im ≤ A*Real.sqrt w)
    (hlaw : HasAveragedLocalLawAtSizeOn N P G
      (fun n ω w ↦ signedSampleSchurNormalizedTrace (N n) (X n ω) (Y n ω)
        (x n) (y n) (e n ω) w) m₀ a (C*R₀)) {ε : ℝ} (hε : 0 < ε) :
    let grid := fun n ↦ EdgeRadiusGrid.dyadic (hη n) (hR₀ n)
    Tendsto (fun n ↦ (P n).real {ω | ¬ ∀ j : Fin ((grid n).steps+1),
      let R := (grid n).radius j
      ((Finset.univ.filter (fun i ↦ |signedSampleSchurEigenvalue (N n) (X n ω) (Y n ω)
        (x n) (y n) (e n ω) i| ≤ C*R)).card : ℝ) ≤
          (2*Γ*A*C*Real.sqrt C)*(N n)*(R*Real.sqrt R)+(N n:ℝ)^ε}) atTop (𝓝 0) := by
  intro grid
  let J := fun n ↦ Fin ((grid n).steps+1)
  let width := fun n (j : J n) ↦ C*(grid n).radius j
  let m := fun n (ω : Ω n) w ↦ signedSampleSchurNormalizedTrace (N n) (X n ω) (Y n ω)
    (x n) (y n) (e n ω) w
  let bad := fun n (j : J n) ↦ G n ∩ {ω : Ω n |
    (N n:ℝ)^(ε/2) / ((N n:ℝ)*width n j) < ‖m n ω (width n j) - m₀ n ω (width n j)‖}
  have domain (n : ℕ) (hs : (N n:ℝ)^(-1+a) ≤ C*η n) (j : J n) :
      (N n:ℝ)^(-1+a) ≤ width n j ∧ width n j ≤ C*R₀ :=
    ⟨hs.trans (mul_le_mul_of_nonneg_left ((grid n).radius_bounds j).1 hC.le),
      mul_le_mul_of_nonneg_left ((grid n).radius_bounds j).2 hC.le⟩
  have hreal : Tendsto (fun n ↦ (N n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have grow (d : ℝ) (hd : 0 < d) : Tendsto (fun n ↦ (N n:ℝ)^d) atTop atTop :=
    (tendsto_rpow_atTop hd).comp hreal
  have card : ∀ᶠ n in atTop, Fintype.card (J n) ≤ N n := by
    filter_upwards [hscale, (grow a ha).eventually_ge_atTop (C*R₀)] with n hs hbig
    have hn' := Nat.cast_pos (α := ℝ) |>.mpr (hn n)
    have hpow : (N n:ℝ)^a = (N n:ℝ)*(N n:ℝ)^(-1+a) := by
      conv_lhs => rw [show a = 1+(-1+a) by ring, Real.rpow_add hn', Real.rpow_one]
    rw [hpow] at hbig
    have hr : R₀ ≤ (N n:ℝ)*η n := by
      apply (mul_le_mul_iff_right₀ hC).mp
      calc C*R₀ ≤ (N n:ℝ)*(N n:ℝ)^(-1+a) := hbig
           _ ≤ (N n:ℝ)*(C*η n) := mul_le_mul_of_nonneg_left hs hn'.le
           _ = _ := by ring
    have hsteps := EdgeRadiusGrid.dyadic_steps_le_clog (hη n) (hR₀ n) hr
    simp only [J, grid, Fintype.card_fin]
    generalize hsize : N n = k at *
    cases k with
    | zero => simp at hn'
    | succ k => exact Nat.succ_le_succ (hsteps.trans (Nat.clog_le_of_le_pow k.lt_two_pow_self))
  have decay : Tendsto (fun n ↦ (N n:ℝ)^(-2:ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2)).comp hreal
  have bound := hG.add decay
  rw [zero_add] at bound
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds bound
    (.of_forall fun _ ↦ measureReal_nonneg)
  filter_upwards [hscale, hdim, hsqrt, card, hlaw (ε/2) (half_pos hε) 3 (by norm_num),
    (grow _ (half_pos hε)).eventually_ge_atTop (2*Γ)] with n hs hd hm hcard hl hlarge
  have tail (j : J n) : (P n).real (bad n j) ≤ (N n:ℝ)^(-3:ℝ) :=
    hl (width n j) (domain n hs j).1 (domain n hs j).2
  apply (measureReal_mono (μ := P n) (s₂ := (G n \ ⋃ j, bad n j)ᶜ) ?_).trans
  · apply (finiteGridLocalLaw_failure_le (P n) (G n) (bad n) _ tail).trans
    apply add_le_add_right
    calc (Fintype.card (J n):ℝ)*(N n:ℝ)^(-3:ℝ) ≤ (N n:ℝ)*(N n:ℝ)^(-3:ℝ) :=
           mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
         _ = _ := by
           conv_lhs => lhs; rw [← Real.rpow_one (N n:ℝ)]
           rw [← Real.rpow_add (Nat.cast_pos.mpr (hn n))]
           norm_num
  · intro ω hf hω
    apply hf
    intro j
    have herr : ‖m n ω (width n j) - m₀ n ω (width n j)‖ ≤
        (N n:ℝ)^(ε/2)/((N n:ℝ)*width n j) := by
      by_contra! h
      exact hω.2 (Set.mem_iUnion.mpr ⟨j,hω.1,h⟩)
    have count := signedSampleSchur_count_of_local_law (N n) (X n ω) (Y n ω) (x n) (y n)
      (e n ω) (m₀ n ω (width n j)) (hn n) hd.1 ((hη n).trans_le ((grid n).radius_bounds j).1)
      hC hΓ hA (Real.rpow_nonneg (Nat.cast_nonneg _) _) hd.2
      (hm ω hω.1 _ (domain n hs j).1 (domain n hs j).2) herr
    apply count.trans
    apply add_le_add le_rfl
    calc 2*Γ*(N n:ℝ)^(ε/2) ≤ (N n:ℝ)^(ε/2)*(N n:ℝ)^(ε/2) :=
           mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg (Nat.cast_nonneg _) _)
         _ = _ := by rw [← Real.rpow_add (Nat.cast_pos.mpr (hn n)), add_halves]

end Papers.arxiv_2612_50207
