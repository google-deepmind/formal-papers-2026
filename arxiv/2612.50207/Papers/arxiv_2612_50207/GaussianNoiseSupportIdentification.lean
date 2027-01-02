/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianNoiseEdgeRestoration
public import Papers.arxiv_2612_50207.StieltjesSupportEdge
import Mathlib.Tactic

/-! # Identifying the upper bound furnished by spectral confinement

The qualitative input relates the sample roots to the endpoint of a positive
limiting weighted measure. The explicit candidate edge does not enter this input.
The exterior Gaussian trace equations identify an upper bound for that endpoint.
-/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal ContDiff

private abbrev ArraySpace (n p q : ℕ) := (Fin n × (Fin p ⊕ Fin q)) → ℝ

/-- In the standard Gaussian experiment, the roots are confined above the
right endpoint of a finite limiting measure. The sum of the two normalized
marginal traces identifies that measure for sufficiently large real shifts. -/
def StandardGaussianRidgeNoiseSupport (g k x y : ℝ) : Prop :=
  ∀ p q : ℕ → ℕ, Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g) →
    Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k) →
    ∃ (r : ℝ) (μ : Measure ℝ), IsFiniteMeasure μ ∧
      (∀ᵐ a ∂μ, a ≤ r) ∧ (∀ d > 0, 0 < μ (Ioi (r-d))) ∧
      (∀ ε > 0, Tendsto (fun n ↦ standardGaussianRidgeNoiseTail n (p n) (q n) x y (r+ε))
        atTop (𝓝 0)) ∧
      ∀ s > max 1 r, TendsToZeroInProbability
        (fun n ↦ Measure.pi fun _ : Fin n × (Fin (p n) ⊕ Fin (q n)) ↦ gaussianReal 0 1)
        (fun n z ↦ let v := bulkResolventTraces n (fun i j ↦ z (i,j)) x y s
                   v.1+v.2-(∫ a, (s-a)⁻¹ ∂μ))

private theorem trace_sum_target_unique {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)] (Z : ∀ n, Ω n → ℝ × ℝ)
    (a : ℝ × ℝ) (b : ℝ)
    (hZ : TendsToZeroInProbability P (fun n z ↦ dist (Z n z) a))
    (hS : TendsToZeroInProbability P (fun n z ↦ (Z n z).1+(Z n z).2-b)) :
    a.1 + a.2 = b := by
  by_contra h
  let δ := |a.1+a.2-b|/4
  have hδ : 0 < δ := div_pos (abs_pos.mpr (sub_ne_zero.mpr h)) (by norm_num)
  let A (n : ℕ) := {z : Ω n | δ ≤ |dist (Z n z) a|}
  let B (n : ℕ) := {z : Ω n | δ ≤ |(Z n z).1+(Z n z).2-b|}
  have hf := ((hZ δ hδ).add (hS δ hδ))
  rw [zero_add] at hf
  obtain ⟨n,hn⟩ := (hf.eventually_lt_const (zero_lt_one : (0:ℝ≥0∞)<1)).exists
  change P n (A n) + P n (B n) < 1 at hn
  have hcover : (univ : Set (Ω n)) ⊆ A n ∪ B n := by
    intro z _
    by_contra hbad
    have h₁ : dist (Z n z) a < δ := by
      apply lt_of_not_ge
      intro hz
      exact hbad (Or.inl (by simpa [A, abs_of_nonneg dist_nonneg] using hz))
    have h₂ : |(Z n z).1+(Z n z).2-b| < δ :=
      lt_of_not_ge fun hz ↦ hbad (Or.inr hz)
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at h₁
    have hx := abs_lt.mp h₁.1
    have hy := abs_lt.mp h₁.2
    have hs := abs_lt.mp h₂
    have h₃ : |a.1+a.2-b| < 3*δ := abs_lt.mpr ⟨by linarith, by linarith⟩
    dsimp [δ] at h₃
    linarith [abs_nonneg (a.1+a.2-b)]
  have hc := (measure_mono (μ := P n) hcover).trans (measure_union_le _ _)
  rw [measure_univ] at hc
  exact hn.not_ge hc

/-- On the canonical Gaussian arrays, the above-one marginal trace limits
identify an upper bound for the right endpoint of any proposed limiting
positive measure. This identification requires no no-outlier estimate. -/
theorem gaussian_noise_support_endpoint_le {g k x y r : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hx : 0 < x) (hy : 0 < y) (p q : ℕ → ℕ)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k))
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hs : ∀ᵐ a ∂μ, a ≤ r)
    (hm : ∀ d > 0, 0 < μ (Ioi (r-d)))
    (htrace : ∀ s > max 1 r, TendsToZeroInProbability
      (fun n ↦ Measure.pi fun _ : Fin n × (Fin (p n) ⊕ Fin (q n)) ↦ gaussianReal 0 1)
      (fun n z ↦ let v := bulkResolventTraces n (fun i j ↦ z (i,j)) x y s
                 v.1+v.2-(∫ a, (s-a)⁻¹ ∂μ))) :
    r ≤ (candidateEdgeValues g k (x,y)).1 := by
  let v := exteriorTracePair g k x y
  let f (s : ℝ) := (v s).1 + (v s).2
  apply stieltjes_endpoint_le_of_analytic (f := f) μ hs hm
  · intro t ht
    have h : ContDiffAt ℝ ω v t := (exteriorTracePair_analyticAt hg hk hx hy ht).contDiffAt
    exact (h.fst.add h.snd).analyticAt
  · intro s hs'
    let P (n : ℕ) : Measure (ArraySpace n (p n) (q n)) := Measure.pi fun _ ↦ gaussianReal 0 1
    let W (n : ℕ) (z : ArraySpace n (p n) (q n)) (i : Fin n) (j : Fin (p n) ⊕ Fin (q n)) :=
      z (i,j)
    have hG := gaussian_bulkResolventTraces_tendsto_exterior P W
      (.of_forall fun _ ↦ HasLaw.id) hg hk hx hy ((le_max_left _ _).trans_lt hs') hp hq
      (bulkRowCount_div_tendsto_one false)
    exact trace_sum_target_unique P (fun n z ↦ bulkResolventTraces n (W n z) x y s)
      (v s) _ hG (htrace s hs')

/-- Qualitative confinement at the unknown support endpoint and the above-one
trace identification imply the explicit upper bound at every positive tolerance. -/
theorem StandardGaussianRidgeNoiseSupport.upperEdge {g k x y : ℝ}
    (h : StandardGaussianRidgeNoiseSupport g k x y) (hg : 0<g) (hk : 0<k)
    (hx : 0<x) (hy : 0<y) : StandardGaussianRidgeNoiseUpperEdge g k x y := by
  intro p q hp hq η hη
  obtain ⟨r,μ,hfinite,hs,hm,htail,htrace⟩ := h p q hp hq
  have hr := gaussian_noise_support_endpoint_le hg hk hx hy p q hp hq μ hs hm htrace
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (htail η hη) (fun _ ↦ zero_le)
  intro n
  apply measure_mono
  rintro z ⟨j,hj⟩
  exact ⟨j, (add_le_add_left hr η).trans_lt hj⟩

private theorem translated_moment_le {ι : Type*} [Fintype ι] (u : ι → ℝ) {M : ℝ}
    (hM : 0 < M) (hu : ∀ i, |u i| ≤ M) (k : ℕ) :
    (∑ i, (M+u i)^k)/(Fintype.card ι : ℝ) ≤ M^k + (2*M)^k *
      ((Finset.univ.filter (fun i ↦ 0 < u i)).card / (Fintype.card ι : ℝ)) := by
  classical
  let S := Finset.univ.filter (fun i ↦ 0 < u i)
  have hb (i : ι) : (M+u i)^k ≤ M^k + (if 0 < u i then (2*M)^k else 0) := by
    have hp : 0 ≤ M+u i := by linarith [(abs_le.mp (hu i)).1]
    split_ifs with h
    · exact (pow_le_pow_left₀ hp (by linarith [(abs_le.mp (hu i)).2]) k).trans
        (le_add_of_nonneg_left (pow_nonneg hM.le k))
    · rw [add_zero]
      exact pow_le_pow_left₀ hp (by linarith) k
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hb i)
  have hsum' : (∑ i, (M+u i)^k) ≤ (Fintype.card ι : ℝ)*M^k + S.card*(2*M)^k := by
    simpa only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, S] using hsum
  by_cases hn : Fintype.card ι = 0
  · simp [hn, pow_nonneg hM.le]
  · have hN := (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn) : (0:ℝ)<Fintype.card ι)
    apply (div_le_iff₀ hN).mpr
    exact hsum'.trans_eq (by dsimp [S]; field_simp)

/-- Suppose that a bounded array has a vanishing fraction of positive eigenvalues.
If the normalized trace powers of its positive translation converge, and the
roots of the limiting moments recover the limiting norm, the probability of
any eigenvalue exceeding a fixed positive tolerance tends to zero. -/
theorem upper_tail_of_vanishing_positive_fraction {Ω ι : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (ι n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (u : ∀ n, Ω n → ι n → ℝ) {M L : ℝ} (hM : 0 < M)
    (hb : Tendsto (fun n ↦ P n {z | ∃ i, M < |u n z i|}) atTop (𝓝 0))
    (hf : TendsToZeroInProbability P (fun n z ↦
      ((Finset.univ.filter (fun i ↦ 0 < u n z i)).card : ℝ)/(Fintype.card (ι n) : ℝ)))
    (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k)
    (htr : ∀ k, TendsToZeroInProbability P (fun n z ↦
      (∑ i, (M+u n z i)^k)/(Fintype.card (ι n) : ℝ) - a k))
    (hfaith : Tendsto (fun k : ℕ ↦ (a k)^((k:ℝ)⁻¹)) atTop (𝓝 L))
    (hnorm : ∀ h > 0, Tendsto (fun n ↦ P n {z | ∃ i, L+h < |M+u n z i|}) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n ↦ P n {z | ∃ i, ε < u n z i}) atTop (𝓝 0) := by
  classical
  have hmoment (k : ℕ) : a k ≤ M^k := by
    by_contra! h
    let d := (a k - M^k)/3
    let K := (2*M)^k
    have hd : 0 < d := div_pos (sub_pos.mpr h) (by norm_num)
    have hK : 0 < K := pow_pos (by positivity) _
    let A n := {z : Ω n | ∃ i, M < |u n z i|}
    let frac (n : ℕ) (z : Ω n) :=
      ((Finset.univ.filter (fun i ↦ 0 < u n z i)).card : ℝ) / Fintype.card (ι n)
    let T (n : ℕ) (z : Ω n) := (∑ i, (M+u n z i)^k)/(Fintype.card (ι n) : ℝ)
    let B n := {z : Ω n | d/K ≤ |frac n z|}
    let C n := {z : Ω n | d ≤ |T n z - a k|}
    have hsum := (hb.add (hf (d/K) (div_pos hd hK))).add (htr k d hd)
    simp only [zero_add] at hsum
    obtain ⟨n,hn⟩ := (hsum.eventually_lt_const (zero_lt_one : (0:ℝ≥0∞)<1)).exists
    change P n (A n)+P n (B n)+P n (C n) < 1 at hn
    have hc : (univ : Set (Ω n)) ⊆ (A n ∪ B n) ∪ C n := by
      intro z _
      by_contra hz
      have hbound (i : ι n) : |u n z i| ≤ M :=
        le_of_not_gt fun hi ↦ hz (Or.inl (Or.inl ⟨i,hi⟩))
      have hfz : frac n z < d/K := (le_abs_self _).trans_lt
        (lt_of_not_ge fun hi ↦ hz (Or.inl (Or.inr hi)))
      have htz : |T n z - a k| < d := lt_of_not_ge fun hi ↦ hz (Or.inr hi)
      have hu : T n z ≤ M^k + K * frac n z := translated_moment_le _ hM hbound k
      have hprod := (lt_div_iff₀ hK).mp hfz
      rw [mul_comm] at hprod
      dsimp [d] at hprod htz
      linarith [(abs_lt.mp htz).1]
    have htotal := (measure_mono (μ := P n) hc).trans ((measure_union_le _ _).trans
      (add_le_add (measure_union_le _ _) le_rfl))
    rw [measure_univ] at htotal
    exact hn.not_ge htotal
  have hL : L ≤ M := le_of_tendsto hfaith (by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    exact (Real.rpow_le_rpow (ha k) (hmoment k) (by positivity)).trans_eq
      (Real.pow_rpow_inv_natCast hM.le hk.ne'))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hnorm ε hε) (fun _ ↦ zero_le)
  intro n
  apply measure_mono
  rintro z ⟨i,hi⟩
  exact ⟨i, (add_lt_add_of_le_of_lt hL hi).trans_le (le_abs_self _)⟩

end Papers.arxiv_2612_50207.SphericalDesign
