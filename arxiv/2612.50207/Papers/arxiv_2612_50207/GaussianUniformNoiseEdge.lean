/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianLargestNoiseRoot
public import Papers.arxiv_2612_50207.NoiseRootPenaltyOrder
public import Papers.arxiv_2612_50207.CompactPenaltyBrackets
import Mathlib.Tactic

/-! # The largest noise root on compact sets of positive penalties -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- For a finite family of functions decreasing in both penalties, pointwise
convergence in probability to a continuous limit gives uniform convergence on
each compact subset of the positive quadrant. The bracketing points may lie
outside the compact set, so pointwise convergence is used on the open quadrant. -/
theorem compact_uniform_tail_of_antitone_penalties {ι : Type*} [Fintype ι]
    (P : ∀ n, Measure (Ω n)) (X : ι → ∀ n, Ω n → ℝ × ℝ → ℝ) (e : ℝ × ℝ → ℝ)
    (hmono : ∀ i n ω (a b : ℝ × ℝ), 0 < a.1 → 0 < a.2 → a ≤ b → X i n ω b ≤ X i n ω a)
    (he : ∀ z : ℝ × ℝ, 0 < z.1 → 0 < z.2 → ContinuousAt e z)
    (hpoint : ∀ i (z : ℝ × ℝ), 0 < z.1 → 0 < z.2 →
      TendsToZeroInProbability P (fun n ω ↦ X i n ω z - e z))
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hpos : ∀ z ∈ K, 0 < z.1 ∧ 0 < z.2)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P n {ω | ∃ i z, z ∈ K ∧ ε ≤ |X i n ω z - e z|}) atTop (𝓝 0) := by
  classical
  obtain ⟨D,hD,hcover⟩ := exists_finite_penalty_brackets hK hpos he (half_pos hε)
  let F := (Finset.univ : Finset ι) ×ˢ D
  let bad (j : ι × (ℝ × ℝ)) (n : ℕ) := {ω : Ω n | ε/2 ≤ |X j.1 n ω j.2 - e j.2|}
  have tail (j) (hj : j ∈ F) : Tendsto (fun n ↦ P n (bad j n)) atTop (𝓝 0) := by
    obtain ⟨hx,hy⟩ := hD j.2 (Finset.mem_product.mp hj).2
    exact hpoint j.1 j.2 hx hy (ε/2) (half_pos hε)
  have hsum : Tendsto (fun n ↦ ∑ j ∈ F, P n (bad j n)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum F tail
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
  intro n
  apply (measure_mono (t := ⋃ j ∈ F, bad j n) ?_).trans (measure_biUnion_finset_le F _)
  rintro ω ⟨i,z,hz,hbig⟩
  obtain ⟨a,ha,b,hb,haz,hzb,hea,heb⟩ := hcover z hz
  by_contra hbad
  have close (v : ℝ × ℝ) (hv : v ∈ D) : |X i n ω v - e v| < ε/2 := by
    apply lt_of_not_ge
    intro h
    exact hbad (mem_iUnion.mpr ⟨(i,v), mem_iUnion.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, hv⟩, h⟩⟩)
  have hza := hmono i n ω a z (hD a ha).1 (hD a ha).2 haz
  have hbz := hmono i n ω z b (hpos z hz).1 (hpos z hz).2 hzb
  apply (not_lt_of_ge hbig) (abs_lt.mpr ⟨?_, ?_⟩)
  · linarith only [(abs_lt.mp (close b hb)).1, (abs_lt.mp heb).1, hbz]
  · linarith only [(abs_lt.mp (close a ha)).2, (abs_lt.mp hea).2, hza]

variable {p q : ℕ → ℕ}
local notation "J" n => Fin (p n + 1) ⊕ Fin (q n + 1)

/-- In the Gaussian model one noise restoration works for all compact sets of
positive penalties. The probability of an error of size ε anywhere on the set,
under either centering, tends to zero. Equivalently, the largest absolute error
over the set and both centerings converges to zero in probability. -/
theorem gaussian_paired_largestNoiseRoot_uniform_on_compacts_of_fanSunWang
    (hFSW : FanSunWangGOEPolynomialConvergence) (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n)) (μ : ∀ n, EuclideanSpace ℝ (J n))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1) {ρ : ℝ} (hρ : |ρ| < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (μ n) (covariance ρ (u n) (v n))) (P n)) :
    ∃ B : PairedBulkRestoration P (fun c n ↦ ccaAnalysisRows (R n) (μ n) c) ρ,
      ∀ {g k : ℝ}, 0 < g → 0 < k →
        Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g) →
        Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k) →
        ∀ K : Set (ℝ × ℝ), IsCompact K → (∀ z ∈ K, 0 < z.1 ∧ 0 < z.2) →
        let e := fun z ↦ (candidateEdgeValues g k z).1
        let L := fun c n (ω : Ω n) (z : ℝ × ℝ) ↦ largestNoiseRoot n (B.noise c n ω) z.1 z.2
        (∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧ ε ≤ |L c n ω z - e z|})
          atTop (𝓝 0)) ∧
        TendsToZeroInProbability P (fun n ω ↦ ⨆ c : Bool, ⨆ z : K, |L c n ω z - e z|) := by
  obtain ⟨B,hB⟩ :=
    gaussian_paired_largestNoiseRoot_tendsto_edge_of_fanSunWang hFSW P R μ u v hu hv hρ hi hl
  refine ⟨B, ?_⟩
  intro g k hg hk hp hq K hK hpos e L
  have htail {ε : ℝ} (hε : 0 < ε) :
      Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧ ε ≤ |L c n ω z - e z|}) atTop (𝓝 0) :=
    compact_uniform_tail_of_antitone_penalties P L e
      (fun c n ω a _ hx hy hab ↦
        largestNoiseRoot_antitone_penalties n (B.noise c n ω) hx hy hab.1 hab.2)
      (fun z hx hy ↦ (candidateEdgeValues_analyticOnNhd hg hk z ⟨hx,hy⟩).continuousAt.fst)
      (fun c _ hx hy ↦ (hB hg hk hx hy hp hq).2 c) hK hpos hε
  refine ⟨fun _ hε ↦ htail hε, ?_⟩
  intro ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (htail (half_pos hε))
    (fun _ ↦ zero_le)
  intro n
  apply measure_mono
  intro ω hω
  change ε ≤ abs (⨆ c : Bool, ⨆ z : K, |L c n ω z - e z|) at hω
  rw [abs_of_nonneg (Real.iSup_nonneg fun c ↦ Real.iSup_nonneg fun z ↦ abs_nonneg _)] at hω
  by_contra hbad
  have hle (c : Bool) (z : K) : |L c n ω z - e z| ≤ ε/2 :=
    le_of_lt (lt_of_not_ge fun h ↦ hbad ⟨c,z,z.2,h⟩)
  exact (half_lt_self hε).not_ge (hω.trans (Real.iSup_le
    (fun c ↦ Real.iSup_le (hle c) (half_pos hε).le) (half_pos hε).le))

end Papers.arxiv_2612_50207.SphericalDesign
