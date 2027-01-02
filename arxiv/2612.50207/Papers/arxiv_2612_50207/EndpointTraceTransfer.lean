/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianEffectiveTraceLimit
import Mathlib.Tactic

/-! # Passage to the endpoint of the exterior trace limits -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Matrix.Norms.L2Operator

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- A bound on the change of the sample statistic on events of probability tending to
one allows passage from fixed levels above one to the endpoint. -/
theorem endpoint_trace_transfer {E : Type*} [PseudoMetricSpace E] (P : ∀ n, Measure (Ω n))
    (A : ℝ → ∀ n, Ω n → E) (f : ℝ → E) (good : ∀ n, Set (Ω n)) (C : ℝ)
    (hgood : Tendsto (fun n ↦ P n (good n)ᶜ) atTop (𝓝 0))
    (hbound : ∀ t, 1 < t → t ≤ 2 → ∀ᶠ n in atTop, ∀ ω ∈ good n,
      dist (A t n ω) (A 1 n ω) ≤ C*(t-1))
    (hf : ContinuousAt f 1)
    (hinter : ∀ t, 1 < t → TendsToZeroInProbability P (fun n ω ↦ dist (A t n ω) (f t))) :
    TendsToZeroInProbability P (fun n ω ↦ dist (A 1 n ω) (f 1)) := by
  intro ε hε
  have hcont : ContinuousAt (fun t : ℝ ↦ C*(t-1) + dist (f t) (f 1)) 1 :=
    (continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).add
      (hf.dist continuousAt_const)
  have hsmall : ∀ᶠ t in 𝓝 (1 : ℝ), C*(t-1) + dist (f t) (f 1) < ε/2 :=
    hcont.eventually_lt continuousAt_const (by simpa using half_pos hε)
  have hnear : ∀ᶠ t in 𝓝[>] (1 : ℝ), C*(t-1) + dist (f t) (f 1) < ε/2 ∧ t < 2 :=
    (hsmall.and (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num))).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ⟨hsmall', ht₂⟩, ht⟩ := (hnear.and self_mem_nhdsWithin).exists
  have hinter' := hinter t ht (ε/2) (half_pos hε)
  have hsum := hgood.add hinter'
  rw [zero_add] at hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hbound t ht ht₂.le] with n hb
  refine (measure_mono (t := (good n)ᶜ ∪ {ω | ε/2 ≤ |dist (A t n ω) (f t)|}) ?_).trans
    (measure_union_le _ _)
  intro ω hω
  by_cases hw : ω ∈ good n
  · right
    change ε/2 ≤ |dist (A t n ω) (f t)|
    change ε ≤ |dist (A 1 n ω) (f 1)| at hω
    rw [abs_of_nonneg dist_nonneg] at hω ⊢
    have hb' := hb ω hw
    rw [dist_comm (A t n ω) (A 1 n ω)] at hb'
    have h₁ := dist_triangle (A 1 n ω) (A t n ω) (f 1)
    have h₂ := dist_triangle (A t n ω) (f t) (f 1)
    linarith only [h₁, h₂, hb', hω, hsmall']
  · exact Or.inl hw

variable {p q : ℕ → ℕ} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
local notation "K" n => Fin (p n) ⊕ Fin (q n)
local notation "J" n => Fin (p n+1) ⊕ Fin (q n+1)

/-- The same Gaussian design bound applies to the raw noise rows and the independent
contrasts. Its constant depends only on the limiting aspect ratios. -/
theorem PairedBulkRestoration.endpoint_design_bound_explicit
    {T : Bool → ∀ n, Ω n → Matrix (Fin n) (J n) ℝ} {ρ : ℝ}
    (B : PairedBulkRestoration P T ρ) {g k : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k)) (c : Bool) :
    Tendsto (fun n ↦ P n {ω | (Real.sqrt n)⁻¹ * ‖B.noise c n ω‖ ≤
      gaussianDesignBound (2*(g+k+1)) 1}ᶜ) atTop (𝓝 0) := by
  let D := g+k+1
  have hD : 0 < D := by dsimp [D]; positivity
  let M := gaussianDesignBound (2*D) 1
  have hrgrow : Tendsto (bulkRowCount c) atTop atTop := by
    cases c
    · exact tendsto_id
    · exact tendsto_sub_atTop_nat 1
  have hrate := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.comp hrgrow)
  apply (ENNReal.tendsto_toReal_zero_iff (fun n ↦ measure_ne_top (P n) _)).mp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrate
    (.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
  have hs := (hp.add hq).eventually_lt_const (show g+k < D by dsimp [D]; linarith)
  filter_upwards [hs, eventually_ge_atTop (2 : ℕ)] with n hn hn₂
  have hn₀ : 0 < n := by omega
  have hr : bulkRowCount c n ≤ n := by cases c <;> simp [bulkRowCount]
  have hsum : (p n : ℝ) + q n ≤ D*n :=
    (div_le_iff₀ (Nat.cast_pos.mpr hn₀ : 0 < (n : ℝ))).mp (by rw [add_div]; exact hn.le)
  have hr₂ : n ≤ 2 * bulkRowCount c n := by cases c <;> simp [bulkRowCount] <;> omega
  have hr₂' : (n : ℝ) ≤ 2 * (bulkRowCount c n : ℝ) := by exact_mod_cast hr₂
  have hd : (Fintype.card (K n) : ℝ) ≤ (2*D) * bulkRowCount c n := by
    simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
    exact hsum.trans ((mul_le_mul_of_nonneg_left hr₂' hD.le).trans_eq (by ring))
  obtain ⟨H, hH⟩ := B.restore c n hn₀
  have htail := H.noise_design_tail hn₀ hr (by positivity : 0 ≤ 2*D) hd
  rw [hH, measureReal_def] at htail
  change ((P n) {ω | ¬ (Real.sqrt n)⁻¹ * ‖B.noise c n ω‖ ≤ M}).toReal ≤
    Real.exp (-(bulkRowCount c n : ℝ))
  simpa only [not_le, M] using htail

/-- With either number of independent rows, a fixed bound for the scaled Gaussian
design norm holds with probability tending to one. The divisor is the sample size. -/
theorem PairedBulkRestoration.endpoint_design_bound
    {T : Bool → ∀ n, Ω n → Matrix (Fin n) (J n) ℝ} {ρ : ℝ}
    (B : PairedBulkRestoration P T ρ) {g k : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k)) (c : Bool) :
    ∃ M : ℝ, 0 ≤ M ∧ Tendsto (fun n ↦ P n {ω | (Real.sqrt n)⁻¹ * ‖B.noise c n ω‖ ≤ M}ᶜ)
      atTop (𝓝 0) :=
  ⟨_, by dsimp [gaussianDesignBound]; positivity, B.endpoint_design_bound_explicit hg hk hp hq c⟩

end Papers.arxiv_2612_50207.SphericalDesign
