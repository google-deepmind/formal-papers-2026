/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.EffectiveSpectralWeights
public import Papers.arxiv_2612_50207.EffectiveSpectralMass
public import Papers.arxiv_2612_50207.EffectiveTraceContinuation
public import Papers.arxiv_2612_50207.GaussianSubunitTraceLimits
import Mathlib.Tactic

/-! # Effective traces and the empirical signal Schur complement below one

The signed spectral weights have bounded total variation. On the event that the
noise roots lie below a fixed bound, finitely many trace comparisons above one
therefore control the same trace at any fixed exterior shift above that bound.
-/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Matrix Filter Set MeasureTheory ProbabilityTheory
open scoped Topology

private abbrev Test := {s : ℝ // 1 < s} × {η : ℝ // 0 < η}

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "K" n => Fin (p n) ⊕ Fin (q n)
local notation "J" n => Fin (p n+1) ⊕ Fin (q n+1)

/-- A high-probability noise-root margin at one extends each normalized
effective-block trace limit to a fixed shift above the margin and the candidate edge. -/
theorem PairedBulkRestoration.effective_trace_of_noise_margin {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {T : Bool → ∀ n, Ω n → Matrix (Fin n) (J n) ℝ}
    {ρ : ℝ} (B : PairedBulkRestoration P T ρ) {g k x y t δ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k)) (c : Bool)
    (hδ : 0 < δ) (hgap : Tendsto (fun n ↦ P n {ω | ¬ BulkExterior n x y 1 δ (B.noise c n ω)})
      atTop (𝓝 0)) (ht : 1-δ < t) (he : (candidateEdgeValues g k (x,y)).1 < t) (i j : Fin 2) :
    let z := exteriorTracePair g k x y t
    TendsToZeroInProbability P (fun n ω ↦
      (effectiveBlock n x y t i j (B.noise c n ω)).trace/n - dysonTraceMatrix t z.1 z.2 i j) := by
  let f (s : ℝ) := dysonTraceMatrix s (exteriorTracePair g k x y s).1
    (exteriorTracePair g k x y s).2 i j
  let err (s : ℝ) (n : ℕ) (ω : Ω n) :=
    (effectiveBlock n x y s i j (B.noise c n ω)).trace/n - f s
  have hlaw : ∀ᶠ n in atTop, HasLaw
      (fun ω (l : Fin (bulkRowCount c n) × K n) ↦ B.noise c n ω l.1 l.2)
      (Measure.pi fun _ ↦ gaussianReal 0 1) (P n) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    obtain ⟨H, hH⟩ := B.restore c n hn
    simpa only [← hH] using H.noise_law
  apply tendsToZeroInProbability_of_finite_tests P (err t) (fun z : Test ↦ err z.1.val)
    (fun z ↦ z.2.val) (fun n ↦ {ω | BulkExterior n x y 1 δ (B.noise c n ω)}) hgap
    (fun z ↦ z.2.property) (fun z ↦ gaussian_effectiveBlock_trace_tendsto P (B.noise c)
      hlaw hg hk hx hy z.1.property hp hq (bulkRowCount_div_tendsto_one c) i j)
  intro ε hε
  have hb : 1-δ < 1 := sub_lt_self _ hδ
  obtain ⟨U, hU⟩ := finite_effective_trace_tests (M := g+k+1) (f := f) i j hb ht he
    (fun _ hs ↦ exteriorDysonTrace_entry_analyticAt hg hk hx hy hs i j) hε
  refine ⟨U, ?_⟩
  filter_upwards [(hp.add hq).eventually_lt_const (lt_add_one (g+k)), eventually_gt_atTop (0 : ℕ)]
    with n hdim hn
  intro ω hgood htests
  let W := B.noise c n ω
  let d := fun l ↦ selectedRidgeRoot x y l (bulkGram n W)
  let w := effectiveTraceSpectralWeight n W x y
  have hd : ∀ l, d l ∈ Icc (-1) (1-δ) := roots_mem_of_margin n W hx hy hgood
  let r := (bulkRowCount c n : ℝ)/(n : ℝ)
  have hr : |r| ≤ 1 := by
    have hm : bulkRowCount c n ≤ n := by cases c <;> simp [bulkRowCount]
    rw [abs_of_nonneg (show 0 ≤ r by dsimp [r]; positivity)]
    exact (div_le_iff₀ (Nat.cast_pos.mpr hn : 0 < (n : ℝ))).mpr (by simpa using
      (Nat.cast_le.mpr hm : (bulkRowCount c n : ℝ) ≤ n))
  have hmass (a b : Fin 2) : (∑ l, |w a b l|) ≤ g+k+1 :=
    (effective_score_weight_total_variation n W hx hy a b).trans (by simpa only [add_div] using hdim.le)
  let R (s : ℝ) := r * dysonCoefficient s i j -
    ∑ a : Fin 2, ∑ b : Fin 2, dysonCoefficient s i a * dysonCoefficient s j b *
      (∑ l, w a b l / (s-d l))
  have rep {s : ℝ} (hs : 1-δ < s) :
      (effectiveBlock n x y s i j W).trace/n = R s :=
    effectiveBlock_trace_spectral n W hx hy (fun l ↦ ((hd l).2.trans_lt hs).ne') i j
  have h := hU d w r hd hr hmass (by
    intro z hz
    change dist (R z.1.val) (f z.1.val) < z.2.val
    rw [← rep (hb.trans z.1.property), Real.dist_eq]
    exact htests z hz)
  change dist (R t) (f t) < ε at h
  rw [← rep ht, Real.dist_eq] at h
  exact h

/-- The Schur limit on the exterior branch has diagonal entries given by the two
Dyson equations. Its off-diagonal entry contains the population correlation. -/
theorem exteriorSchur_eq {g k x y t : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hx : 0 < x) (hy : 0 < y) (ht : (candidateEdgeValues g k (x,y)).1 < t) (ρ : ℝ) :
    let z := exteriorTracePair g k x y t
    let w := exteriorScalarInverse g k (x,y) t
    let b := -ρ*w/(z.1*z.2)
    schurFromTraces x y t ρ (dysonTraceMatrix t z.1 z.2) = !![g/z.1,b; b,k/z.2] := by
  intro z w b
  obtain ⟨hu,hv,hD,hw,hn⟩ := exteriorTracePair_dyson_spec hg hk hx hy ht
  have h := hD.schur_eq ρ hu.ne' hv.ne' hn
  dsimp only at h
  rw [hw] at h
  exact h

/-- In the spherical Gaussian model, the four effective traces converge jointly
in probability, and the original signal Schur complement has the corresponding
limit. This holds at each fixed shift above the explicit upper bound on the
noise roots, for both known means and sample centering with divisor n. -/
theorem gaussian_paired_effective_traces_and_schur_above_noise_bound (P : ∀ n, Measure (Ω n))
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
        let M := gaussianDesignBound (2*(g+k+1)) 1
        let δ := min x y / (max x y + M^2)
        0 < δ ∧ ∀ t > 1-δ, ∀ c,
          let z := exteriorTracePair g k x y t
          let F := dysonTraceMatrix t z.1 z.2
          let b := -ρ * exteriorScalarInverse g k (x,y) t / (z.1*z.2)
          (∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ i j,
            ε ≤ |(effectiveBlock n x y t i j (B.noise c n ω)).trace/n - F i j|}) atTop (𝓝 0)) ∧
          HasExteriorSchurLimit P (fun n ↦ ccaAnalysisRows (R n) (μ n) c) B.rotation
            (fun n ↦ order (p n) (q n)) x y t !![g/z.1,b; b,k/z.2] := by
  obtain ⟨B⟩ := gaussian_paired_bulk_restoration P R μ u v hu hv hρ hi hl
  refine ⟨B, ?_⟩
  intro g k x y hg hk hx hy hp hq M δ
  obtain ⟨hδ, hgap⟩ := B.noise_margin_at_one hg hk hx hy hp hq
  have he : (candidateEdgeValues g k (x,y)).1 ≤ 1-δ :=
    candidateEdge_le_gaussianNoiseBound hg hk hx hy
  refine ⟨hδ, ?_⟩
  intro t ht c z F b
  have hentry := B.effective_trace_of_noise_margin hg hk hx hy hp hq c hδ (hgap c) ht (he.trans_lt ht)
  refine ⟨fun ε hε ↦ four_trace_tails P _ hentry hε, ?_⟩
  rw [← exteriorSchur_eq hg hk hx hy (he.trans_lt ht) ρ]
  apply B.schur_limit_of_bulk_limits hρ.le hg hk hx hy hp hq c (sub_pos.mpr ht)
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hgap c) (fun _ ↦ zero_le)
    intro n
    apply measure_mono
    intro ω hbad hgood
    apply hbad
    intro l
    have h := hgood l
    linarith
  · intro i j ε hε
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hentry i j ε hε)
      (fun _ ↦ zero_le) (fun _ ↦ measure_mono fun _ hw ↦ hw.2)

end Papers.arxiv_2612_50207.SphericalDesign
