/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianNoiseEdgeFromGOE
public import Papers.arxiv_2612_50207.ExteriorTraceSecant
public import Papers.arxiv_2612_50207.NoiseTraceSecant
import Mathlib.Tactic

/-! # Convergence of the largest noise root at fixed penalties -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- If the largest root were below the edge by a fixed amount, the finite
spectral formula would bound the change in the first trace between any two
exterior levels. Two fixed levels where the limiting trace violates that
bound suffice to rule out this event in probability. -/
theorem largestNoiseRoot_lower_tail_of_exterior_traces
    {m : ℕ → ℕ} (P : ∀ n, Measure (Ω n))
    (W : ∀ n, Ω n → Matrix (Fin (m n)) (Fin (p n) ⊕ Fin (q n)) ℝ)
    {g k x y : ℝ} (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (htrace : ∀ s > (candidateEdgeValues g k (x,y)).1,
      TendsToZeroInProbability P (fun n ω ↦
        dist (bulkResolventTraces n (W n ω) x y s) (exteriorTracePair g k x y s)))
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n ↦ P n {ω | largestNoiseRoot n (W n ω) x y ≤
      (candidateEdgeValues g k (x,y)).1 - η}) atTop (𝓝 0) := by
  let K := ((g+1)/x)/η^2
  let z := exteriorTracePair g k x y
  obtain ⟨s,t,hs,hst,hd⟩ := exists_exteriorTracePair_steep_secant hg hk hx hy K
  let ε := ((z s).1 - (z t).1 - K*(t-s))/3
  have hε : 0 < ε := by
    change 0 < ((z s).1 - (z t).1 - K*(t-s))/3
    change K*(t-s) < (z s).1 - (z t).1 at hd
    linarith
  let Z (a : ℝ) (n : ℕ) (ω : Ω n) := bulkResolventTraces n (W n ω) x y a
  let bad (a : ℝ) (n : ℕ) := {ω : Ω n | ε ≤ |dist (Z a n ω) (z a)|}
  have tail (a : ℝ) (ha : (candidateEdgeValues g k (x,y)).1 < a) :
      Tendsto (fun n ↦ P n (bad a n)) atTop (𝓝 0) := htrace a ha ε hε
  have hsum := (tail s hs).add (tail t (hs.trans hst))
  rw [zero_add] at hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hp.eventually_lt_const (lt_add_one g)] with n hn
  apply (measure_mono (t := bad s n ∪ bad t n) ?_).trans (measure_union_le _ _)
  intro ω hlow
  by_contra h
  have close (a : ℝ) (ha : ω ∉ bad a n) : |(Z a n ω).1 - (z a).1| < ε := by
    have habs : |dist (Z a n ω) (z a)| < ε := lt_of_not_ge ha
    rw [abs_of_nonneg dist_nonneg, Prod.dist_eq, max_lt_iff] at habs
    simpa only [Real.dist_eq] using habs.1
  have h₁ := (abs_lt.mp (close s (fun hbad ↦ h (Or.inl hbad)))).1
  have h₂ := (abs_lt.mp (close t (fun hbad ↦ h (Or.inr hbad)))).2
  have hmass : (p n : ℝ)/(n*x) ≤ (g+1)/x := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right hn.le hx.le
  have hbd : (Z s n ω).1 - (Z t n ω).1 ≤ K*(t-s) :=
    (bulkResolventTraces_fst_secant_le n (W n ω) hx hy hη hs hst hlow).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmass (sq_nonneg η))
        (sub_nonneg.mpr hst.le))
  dsimp only [ε] at h₁ h₂ hε
  linarith only [h₁,h₂,hbd,hε]

private theorem prob_tendsto_one_of_compl (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (G : ∀ n, Set (Ω n))
    (h : Tendsto (fun n ↦ P n (G n)ᶜ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ P n (G n)) atTop (𝓝 1) := by
  have hl := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ENNReal))) h
    (Or.inl ENNReal.one_ne_top)
  rw [tsub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
  · intro n
    apply tsub_le_iff_right.mpr
    simpa only [union_compl_self, measure_univ] using measure_union_le (μ := P n) (G n) (G n)ᶜ
  · exact fun n ↦ prob_le_one

local notation "J" n => Fin (p n + 1) ⊕ Fin (q n + 1)

/-- For both known means and sample centering, the largest noise root
converges in probability to the same edge. With probability tending to one,
both roots strictly exceed e−η. The divisor is the original sample size n. -/
theorem gaussian_paired_largestNoiseRoot_tendsto_edge_of_fanSunWang
    (hFSW : FanSunWangGOEPolynomialConvergence) (P : ∀ n, Measure (Ω n))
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
        let e := (candidateEdgeValues g k (x,y)).1
        let L := fun c n (ω : Ω n) ↦ largestNoiseRoot n (B.noise c n ω) x y
        (∀ η > 0, Tendsto (fun n ↦ P n {ω | ∀ c, e-η < L c n ω}) atTop (𝓝 1)) ∧
        ∀ c, TendsToZeroInProbability P (fun n ω ↦ L c n ω - e) := by
  obtain ⟨B,htrace⟩ := gaussian_paired_exterior_limits_of_fanSunWang hFSW P R μ u v hu hv hρ hi hl
  refine ⟨B, ?_⟩
  intro g k x y hg hk hx hy hp hq e L
  have lower (c : Bool) {η : ℝ} (hη : 0 < η) :
      Tendsto (fun n ↦ P n {ω | L c n ω ≤ e-η}) atTop (𝓝 0) :=
    largestNoiseRoot_lower_tail_of_exterior_traces P (B.noise c) hg hk hx hy hp
      (fun s hs ↦ (htrace hg hk hx hy hp hq s hs c).1) hη
  constructor
  · intro η hη
    apply prob_tendsto_one_of_compl
    have hsum := (lower false hη).add (lower true hη)
    rw [zero_add] at hsum
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
    intro n
    apply (measure_mono (t := {ω | L false n ω ≤ e-η} ∪ {ω | L true n ω ≤ e-η}) ?_).trans
      (measure_union_le _ _)
    intro ω hω
    by_contra hh
    apply hω
    intro c
    cases c
    · exact lt_of_not_ge fun h ↦ hh (Or.inl h)
    · exact lt_of_not_ge fun h ↦ hh (Or.inr h)
  · intro c η hη
    have hhalf := half_pos hη
    have upper := B.joint_noise_upper_edge_of_standard hg hk hx hy hp hq
      (((hFSW.ambientTranslatedLimits hg hk).shiftedPencilMoments hg hk).upperEdge hg hk hx hy) hhalf
    have hsum := (lower c hhalf).add upper
    rw [zero_add] at hsum
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
    intro n
    apply (measure_mono (t := {ω | L c n ω ≤ e-η/2} ∪ {ω | ∃ b j,
      e+η/2 < selectedRidgeRoot x y j (bulkGram n (B.noise b n ω))}) ?_).trans
      (measure_union_le _ _)
    intro ω hω
    change η ≤ |L c n ω - e| at hω
    by_cases hlow : L c n ω ≤ e-η/2
    · exact Or.inl hlow
    · have hlarge : e + η/2 < L c n ω := by
        rcases le_abs.mp hω with h | h <;> linarith
      have he : 0 ≤ e := Real.sqrt_nonneg _
      obtain ⟨j,hj⟩ := exists_root_gt_of_lt_largestNoiseRoot n (B.noise c n ω) x y
        (add_nonneg he hhalf.le) hlarge
      exact Or.inr ⟨c,j,hj⟩

end Papers.arxiv_2612_50207.SphericalDesign
