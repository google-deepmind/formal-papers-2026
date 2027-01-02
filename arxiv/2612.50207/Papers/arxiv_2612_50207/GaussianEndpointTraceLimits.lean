/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.EndpointTraceTransfer
public import Papers.arxiv_2612_50207.EndpointExteriorTargets
public import Papers.arxiv_2612_50207.EndpointMarginalBounds
public import Papers.arxiv_2612_50207.EndpointEffectiveBounds
import Mathlib.Tactic

/-! # Gaussian bulk trace limits at t = 1 for known means and sample centering -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Matrix.Norms.L2Operator

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "K" n => Fin (p n) ⊕ Fin (q n)
local notation "J" n => Fin (p n+1) ⊕ Fin (q n+1)

/-- Joint convergence of the marginal traces and all four effective traces on a common
bulk restoration at the fixed level one. The distance on the pair is the maximum
of the two coordinate errors. -/
theorem PairedBulkRestoration.trace_limits_at_one {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)]
    {T : Bool → ∀ n, Ω n → Matrix (Fin n) (J n) ℝ} {ρ : ℝ}
    (B : PairedBulkRestoration P T ρ) {g k x y : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k)) (c : Bool) {ε : ℝ} (hε : 0 < ε) :
    let u := exteriorTracePair g k x y 1
    let F := dysonTraceMatrix 1 u.1 u.2
    Tendsto (fun n ↦ P n {ω | ε ≤ dist (bulkResolventTraces n (B.noise c n ω) x y 1) u ∨
      ∃ i j, ε ≤ |(effectiveBlock n x y 1 i j (B.noise c n ω)).trace/n - F i j|})
      atTop (𝓝 0) := by
  let Z := B.noise c
  let u := exteriorTracePair g k x y
  let F (t : ℝ) := dysonTraceMatrix t (u t).1 (u t).2
  obtain ⟨M, _, hgood⟩ := B.endpoint_design_bound hg hk hp hq c
  let good n := {ω : Ω n | (Real.sqrt n)⁻¹ * ‖Z n ω‖ ≤ M}
  let L := (min x y)⁻¹ ^ 2 * (max x y + M ^ 2)
  have hL : 0 ≤ L := by
    dsimp [L]
    have hu : 0 ≤ max x y := hx.le.trans (le_max_left _ _)
    positivity
  let D := max g k + 1
  have hgD : g < D := by dsimp [D]; linarith [le_max_left g k]
  have hkD : k < D := by dsimp [D]; linarith [le_max_right g k]
  have hpair : TendsToZeroInProbability P (fun n ω ↦
      dist (bulkResolventTraces n (Z n ω) x y 1) (u 1)) := by
    apply endpoint_trace_transfer P (fun t n ω ↦ bulkResolventTraces n (Z n ω) x y t)
      u good (D*L) hgood _ (exteriorTracePair_continuousAt_one hg hk hx hy)
      (fun t ht ↦ B.trace_convergence hg hk hx hy ht hp hq c)
    intro t ht _
    filter_upwards [hp.eventually_lt_const hgD, hq.eventually_lt_const hkD] with n hn₁ hn₂
    intro ω hω
    exact bulkResolventTraces_dist_one_le n (Z n ω) hx hy ht.le hω hn₁.le hn₂.le
  have hlaw : ∀ᶠ n in atTop, HasLaw
      (fun ω (a : Fin (bulkRowCount c n) × K n) ↦ Z n ω a.1 a.2)
      (Measure.pi fun _ ↦ gaussianReal 0 1) (P n) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    obtain ⟨H, hH⟩ := B.restore c n hn
    simpa only [Z, ← hH] using H.noise_law
  let A (t : ℝ) (n : ℕ) (ω : Ω n) (i j : Fin 2) :=
    (effectiveBlock n x y t i j (Z n ω)).trace/n
  have hentry (i j : Fin 2) :
      TendsToZeroInProbability P (fun n ω ↦ A 1 n ω i j - F 1 i j) := by
    let C := 1 + 6*M^2/(min x y) + 9*M^2*L
    have hC : 0 ≤ C := by dsimp [C]; have := lt_min hx hy; positivity
    suffices h : TendsToZeroInProbability P (fun n ω ↦ dist (A 1 n ω i j) (F 1 i j)) by
      intro a ha
      simpa only [Real.dist_eq, abs_abs] using h a ha
    apply endpoint_trace_transfer P (fun t n ω ↦ A t n ω i j) (fun t ↦ F t i j) good C hgood _
      (exteriorDysonTrace_entry_continuousAt_one hg hk hx hy i j) ?_
    · intro t ht ht₂
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      intro ω hw
      have hr : bulkRowCount c n ≤ n := by cases c <;> simp [bulkRowCount]
      have hr' : (bulkRowCount c n : ℝ)/n ≤ 1 :=
        (div_le_one (Nat.cast_pos.mpr hn : 0 < (n : ℝ))).mpr (Nat.cast_le.mpr hr)
      have hR := bulkShiftedPencil_inv_sub_one_norm_le n (Z n ω) hx hy ht.le hw
      have hstep := effectiveBlock_trace_endpoint_le n (Z n ω) hx hy ht.le ht₂ hw
        (D := L) (by simpa only [mul_comm (t-1) L] using hR) i j
      rw [Real.dist_eq]
      exact hstep.trans ((mul_le_of_le_one_left (mul_nonneg (sub_nonneg.mpr ht.le) hC) hr').trans_eq
        (mul_comm (t-1) C))
    · intro t ht a ha
      simpa only [Real.dist_eq, abs_abs, A, F, u] using
        gaussian_effectiveBlock_trace_tendsto P Z hlaw hg hk hx hy ht hp hq
          (bulkRowCount_div_tendsto_one c) i j a ha
  have hfour := four_trace_tails P (fun n ω i j ↦ A 1 n ω i j - F 1 i j) hentry hε
  have htwo := hpair ε hε
  simp only [abs_of_nonneg dist_nonneg] at htwo
  have hsum := htwo.add hfour
  rw [zero_add] at hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
  intro n
  simp only [Set.ofPred_or]
  exact measure_union_le _ _

/-- The original independent Gaussian observations give the six trace limits at
one for both centering conventions. A single rotation and pair of noise arrays
work for every fixed positive penalty pair. -/
theorem gaussian_paired_trace_limits_at_one (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n)) (μ : ∀ n, EuclideanSpace ℝ (J n))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1) {ρ : ℝ} (hρ : |ρ| < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (μ n) (covariance ρ (u n) (v n))) (P n)) :
    ∃ B : PairedBulkRestoration P (fun c n ↦ ccaAnalysisRows (R n) (μ n) c) ρ,
      ∀ {g k x y : ℝ}, 0 < g → 0 < k → 0 < x → 0 < y →
        Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g) →
        Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k) →
        ∀ (c : Bool) (ε : ℝ), 0 < ε →
          let z := exteriorTracePair g k x y 1
          let F := dysonTraceMatrix 1 z.1 z.2
          Tendsto (fun n ↦ P n {ω |
            ε ≤ dist (bulkResolventTraces n (B.noise c n ω) x y 1) z ∨
            ∃ i j, ε ≤ |(effectiveBlock n x y 1 i j (B.noise c n ω)).trace/n - F i j|})
            atTop (𝓝 0) := by
  obtain ⟨B⟩ := gaussian_paired_bulk_restoration P R μ u v hu hv hρ hi hl
  exact ⟨B, fun {_ _ _ _} hg hk hx hy hp hq c _ hε ↦ B.trace_limits_at_one hg hk hx hy hp hq c hε⟩

end Papers.arxiv_2612_50207.SphericalDesign
