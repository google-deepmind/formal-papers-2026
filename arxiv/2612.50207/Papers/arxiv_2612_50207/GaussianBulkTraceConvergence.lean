/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.BulkResidualRowRatio
public import Papers.arxiv_2612_50207.BulkTraceCompactStability
public import Papers.arxiv_2612_50207.BulkTraceResidualComparison
public import Papers.arxiv_2612_50207.TracePairProbability
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Convergence of the two marginal bulk traces at a fixed level above one -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter MeasureTheory ProbabilityTheory
open scoped Topology

private theorem trace_pair_bounds {p q m n : ℕ} (Z : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ)
    {x y ℓ t D : ℝ} (hℓ : 0 < ℓ) (hx : ℓ ≤ x) (hy : ℓ ≤ y) (ht : 1 < t)
    (hd : (p : ℝ)/n + (q : ℝ)/n ≤ D) :
    let z := bulkResolventTraces n Z x y t
    let R := D / (ℓ*(t-1))
    (0 ≤ z.1 ∧ z.1 ≤ R) ∧ (0 ≤ z.2 ∧ z.2 ≤ R) := by
  have block {d : ℕ} (f : Fin d → Fin p ⊕ Fin q) (h : (d : ℝ)/n ≤ D) :
      0 ≤ bulkResolventTrace n Z x y f t ∧
      bulkResolventTrace n Z x y f t ≤ D / (ℓ*(t-1)) := by
    have hs := (bulkResolventTrace_bounds n Z f hℓ hx hy (sub_pos.mpr ht)).1 t (by linarith)
    exact ⟨hs.1, hs.2.trans (div_le_div_of_nonneg_right h (mul_pos hℓ (sub_pos.mpr ht)).le)⟩
  have hp : 0 ≤ (p : ℝ)/n := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hq : 0 ≤ (q : ℝ)/n := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact ⟨block Sum.inl (by linarith), block Sum.inr (by linarith)⟩

private theorem abs_limitResidual_le {p q m n : ℕ} (Z : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ)
    (g k : ℝ) {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 1 < t) (a : Fin 2) :
    |bulkLimitResidual g k x y t (bulkResolventTraces n Z x y t) a| ≤
      (|(if a = 0 then (p : ℝ) else (q : ℝ))/n - (if a = 0 then g else k)| +
        |(m : ℝ)/n-1|) + |bulkTraceResidual n Z x y t a| := by
  let b := bulkLimitResidual g k x y t (bulkResolventTraces n Z x y t) a
  let f := bulkTraceResidual n Z x y t a
  have h := bulkTraceResidual_compare n Z g k hx hy ht.le a
  change |f - b| ≤ _ at h
  calc
    |b| = |(b-f)+f| := by rw [sub_add_cancel]
    _ ≤ |b-f| + |f| := abs_add_le _ _
    _ ≤ _ := add_le_add ((abs_sub_comm b f).le.trans h) le_rfl

/-- For independent standard Gaussian bulk entries, the two normalized block traces
of the inverse pencil converge jointly in probability to the exterior Dyson pair at
each fixed t>1. The sample row count and the Gram divisor may differ. -/
theorem gaussian_bulkResolventTraces_tendsto_exterior {p q m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (Z : ∀ n, Ω n → Matrix (Fin (m n)) (Fin (p n) ⊕ Fin (q n)) ℝ)
    (hZ : ∀ᶠ n in atTop, HasLaw (fun ω (k : Fin (m n) × (Fin (p n) ⊕ Fin (q n))) ↦
      Z n ω k.1 k.2) (Measure.pi fun _ ↦ gaussianReal 0 1) (P n))
    {g k x y t : ℝ} (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) (ht : 1 < t)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k))
    (hm : Tendsto (fun n ↦ (m n : ℝ)/n) atTop (𝓝 1)) :
    TendsToZeroInProbability P (fun n ω ↦
      dist (bulkResolventTraces n (Z n ω) x y t) (exteriorTracePair g k x y t)) := by
  let ℓ := min x y
  let D := g+k+1
  have hℓ : 0 < ℓ := lt_min hx hy
  have hsum : ∀ᶠ n in atTop, (p n : ℝ)/n + (q n : ℝ)/n ≤ D :=
    ((hp.add hq).eventually_lt_const (show g+k < D by dsimp [D]; linarith)).mono
      fun _ h ↦ h.le
  have hd : ∀ᶠ n in atTop, (p n : ℝ) + q n ≤ D*n := by
    filter_upwards [eventually_gt_atTop 0, hsum] with n hn hs
    exact (div_le_iff₀ (Nat.cast_pos.mpr hn : 0 < (n : ℝ))).mp (by rwa [add_div])
  let f := fun n (a : Fin 2) (ω : Ω n) ↦ bulkTraceResidual n (Z n ω) x y t a
  have hres (a : Fin 2) := gaussian_bulkTraceResidual_of_row_ratio P Z hZ a hℓ
    (min_le_left x y) (min_le_right x y) ht hd hm
  apply tracePair_tendsToZeroInProbability_of_residuals P f _ _
    (fun a ↦ (hres a).1) (fun a ↦ (hres a).2)
  intro ε hε
  obtain ⟨δ,hδ,hclose⟩ := bulkLimitResidual_compact_stability hg hk hx hy ht
    (D/(ℓ*(t-1))) hε
  refine ⟨δ/2, half_pos hδ, ?_⟩
  have hquarter : 0 < δ/4 := by positivity
  filter_upwards [hsum, Metric.tendsto_nhds.mp hp (δ/4) hquarter,
    Metric.tendsto_nhds.mp hq (δ/4) hquarter, Metric.tendsto_nhds.mp hm (δ/4) hquarter]
    with n hn hp' hq' hm'
  simp only [Real.dist_eq] at hp' hq' hm'
  intro ω h₀ h₁
  have hb := trace_pair_bounds (Z n ω) hℓ (min_le_left x y) (min_le_right x y) ht hn
  apply hclose _ hb.1.1 hb.1.2 hb.2.1 hb.2.2
  intro a
  have ha : |(if a = 0 then (p n : ℝ) else (q n : ℝ))/n - (if a = 0 then g else k)| < δ/4 := by
    split_ifs <;> assumption
  have hf : |bulkTraceResidual n (Z n ω) x y t a| < δ/2 := by
    fin_cases a
    · exact h₀
    · exact h₁
  exact (abs_limitResidual_le (Z n ω) g k hx hy ht a).trans_lt (by linarith only [ha, hm', hf])

/-- For either centering convention the independent row count divided by n tends to one. -/
theorem bulkRowCount_div_tendsto_one (c : Bool) :
    Tendsto (fun n : ℕ ↦ (bulkRowCount c n : ℝ) / n) atTop (𝓝 1) := by
  cases c with
  | false =>
    apply (tendsto_const_nhds (x := (1 : ℝ))).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simp [bulkRowCount, (Nat.cast_pos.mpr hn : 0 < (n : ℝ)).ne']
  | true =>
    have hl : Tendsto (fun n : ℕ ↦ 1 - 1 / (n : ℝ)) atTop (𝓝 1) := by
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    apply hl.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (show 0 < n from hn)).ne'
    simp [bulkRowCount, Nat.cast_sub hn, sub_div, div_self hn']

/-- A single restoration of the original data gives trace convergence under either choice
of centering. The divisor stays n for the n−1 independent contrasts. -/
theorem PairedBulkRestoration.trace_convergence {p q : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {T : Bool → ∀ n, Ω n → Matrix (Fin n) (Fin (p n + 1) ⊕ Fin (q n + 1)) ℝ} {ρ : ℝ}
    (B : PairedBulkRestoration P T ρ) {g k x y t : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) (ht : 1 < t)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k)) :
    ∀ c, TendsToZeroInProbability P (fun n ω ↦
      dist (bulkResolventTraces n (B.noise c n ω) x y t) (exteriorTracePair g k x y t)) := by
  intro c
  apply gaussian_bulkResolventTraces_tendsto_exterior P (B.noise c) _ hg hk hx hy ht hp hq
    (bulkRowCount_div_tendsto_one c)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  obtain ⟨H,hH⟩ := B.restore c n hn
  simpa only [← hH] using H.noise_law

/-- In the spherical one-pair Gaussian model the bulk traces for known means and sample
centering converge on the original sample spaces. The restoration works for all fixed penalties
and all levels above one. -/
theorem gaussian_paired_bulk_trace_convergence {p q : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Fin (p n + 1) ⊕ Fin (q n + 1)))
    (μ : ∀ n, EuclideanSpace ℝ (Fin (p n + 1) ⊕ Fin (q n + 1)))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n + 1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n + 1)))
    (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1) {ρ : ℝ} (hρ : |ρ| < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (μ n) (covariance ρ (u n) (v n))) (P n)) :
    ∃ B : PairedBulkRestoration P (fun c n ↦ ccaAnalysisRows (R n) (μ n) c) ρ,
      ∀ {g k x y t : ℝ}, 0 < g → 0 < k → 0 < x → 0 < y → 1 < t →
        Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g) →
        Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k) →
        ∀ c, TendsToZeroInProbability P (fun n ω ↦
          dist (bulkResolventTraces n (B.noise c n ω) x y t) (exteriorTracePair g k x y t)) := by
  obtain ⟨B⟩ := gaussian_paired_bulk_restoration P R μ u v hu hv hρ hi hl
  exact ⟨B, fun {_ _ _ _ _} hg hk hx hy ht hp hq ↦ B.trace_convergence hg hk hx hy ht hp hq⟩

end Papers.arxiv_2612_50207.SphericalDesign
