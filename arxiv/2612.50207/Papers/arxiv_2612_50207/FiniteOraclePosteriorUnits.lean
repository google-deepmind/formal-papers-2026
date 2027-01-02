/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianPosteriorSchurLimit
import Mathlib.Tactic

/-! # The finite oracle bulk gap and marginal traces in posterior units -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory Set
open scoped Topology MatrixOrder

/-- The traces of the two diagonal blocks of the inverse posterior bulk matrix,
each divided by the original sample size. -/
noncomputable def posteriorBulkTracePair {p q : ℕ} (n : ℕ)
    (K : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) : ℝ × ℝ :=
  ((K⁻¹.submatrix Sum.inl Sum.inl).trace / n, (K⁻¹.submatrix Sum.inr Sum.inr).trace / n)

private theorem tracePair_smul {p q : ℕ} (n : ℕ) (K : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ)
    {a : ℝ} (ha : a ≠ 0) :
    posteriorBulkTracePair n (a • K) = a⁻¹ • posteriorBulkTracePair n K := by
  classical
  have hi : (a • K)⁻¹ = a⁻¹ • K⁻¹ := by
    by_cases hu : IsUnit K.det
    · let := invertibleOfNonzero ha
      simpa only [invOf_eq_inv] using Matrix.inv_smul K a hu
    · have hz : K.det = 0 := not_ne_iff.mp (isUnit_iff_ne_zero.not.mp hu)
      have hu' : ¬IsUnit (a • K).det := by simp [isUnit_iff_ne_zero, hz]
      rw [nonsing_inv_apply_not_isUnit _ hu', nonsing_inv_apply_not_isUnit _ hu, smul_zero]
  unfold posteriorBulkTracePair
  rw [hi]
  have tr {m : ℕ} (f : Fin m → Fin p ⊕ Fin q) :
      ((a⁻¹ • K⁻¹).submatrix f f).trace / n = a⁻¹ * ((K⁻¹.submatrix f f).trace / n) := by
    change (a⁻¹ • (K⁻¹.submatrix f f)).trace / n = _
    rw [trace_smul, smul_eq_mul, mul_div_assoc]
  exact Prod.ext (tr Sum.inl) (tr Sum.inr)

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n+1) ⊕ Fin (q n+1)

/-- Convert a lower bound and both normalized ridge traces at the finite oracle penalties
to a lower bound and both inverse traces of the actual rotated posterior bulk block. -/
theorem PairedBulkRestoration.posterior_bulk_gap_and_marginals {P : ∀ n, Measure (Ω n)}
    {T : Bool → ∀ n, Ω n → Matrix (Fin n) (J n) ℝ} {ρ X Y : ℝ}
    (B : PairedBulkRestoration P T ρ) (hρ : 0 < ρ) (hρ₁ : ρ < 1) (c : Bool)
    (hbulk : HasPosteriorSchurBulkLimits P (B.noise c) ρ X Y) :
    let x n := oracleRidgePenalty (posteriorAspect (p n) n) ρ
    let y n := oracleRidgePenalty (posteriorAspect (q n) n) ρ
    let a := ρ/(1-ρ^2)
    let K n (ω : Ω n) := (sphericalPosteriorSignalBlocks n (p n) (q n) ρ
      (fun i ↦ WithLp.toLp 2 (T c n ω i)) (B.rotation n)).toBlocks₂₂
    TendsToZeroInProbability P (fun n ω ↦ dist (bulkResolventTraces n (B.noise c n ω)
      (x n) (y n) ρ) (a*(1-X),a*(1-Y))) →
    (∃ d > (0 : ℝ), Tendsto (fun n ↦ P n {ω | d • 1 ≤ K n ω}ᶜ) atTop (𝓝 0)) ∧
      TendsToZeroInProbability P (fun n ω ↦ dist (posteriorBulkTracePair n (K n ω)) (1-X,1-Y)) := by
  intro x y a K hm
  have hr : 0 < 1-ρ^2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).2 (by rwa [abs_of_pos hρ]))
  have ha : 0 < a := div_pos hρ hr
  have hK n (hn : 0 < n) (ω : Ω n) :
      K n ω = a • bulkShiftedPencil n (B.noise c n ω) (x n) (y n) ρ := by
    obtain ⟨H,hH⟩ := B.restore c n hn
    rw [← hH]
    exact H.posterior_bulk_eq_scaled_shifted hρ.ne' hr.ne' ω
  obtain ⟨b,hb,hgap⟩ := hbulk.gap
  constructor
  · refine ⟨a*b, mul_pos ha hb, ?_⟩
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgap
      (Eventually.of_forall fun _ ↦ zero_le)
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    apply measure_mono
    intro ω hbad hok
    apply hbad
    change (a*b) • 1 ≤ K n ω
    rw [hK n hn, ← smul_smul]
    exact smul_le_smul_of_nonneg_left hok ha.le
  · intro ε hε
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hm (a*ε) (mul_pos ha hε)) (Eventually.of_forall fun _ ↦ zero_le)
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    apply measure_mono
    intro ω hω
    let z := bulkResolventTraces n (B.noise c n ω) (x n) (y n) ρ
    let v : ℝ × ℝ := (1-X,1-Y)
    have hz : posteriorBulkTracePair n (K n ω) = a⁻¹ • z := by
      rw [hK n hn, tracePair_smul n _ ha.ne']
      rfl
    change ε ≤ |dist (posteriorBulkTracePair n (K n ω)) v| at hω
    change a*ε ≤ |dist z (a • v)|
    rw [abs_of_nonneg dist_nonneg, hz] at hω
    rw [abs_of_nonneg dist_nonneg]
    have hd : dist z (a • v) = a * dist (a⁻¹ • z) v := by
      calc
        dist z (a • v) = dist (a • (a⁻¹ • z)) (a • v) := by
          rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
        _ = a * dist (a⁻¹ • z) v := by
          simp only [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    rw [hd]
    exact mul_le_mul_of_nonneg_left hω ha.le

end Papers.arxiv_2612_50207.SphericalDesign
