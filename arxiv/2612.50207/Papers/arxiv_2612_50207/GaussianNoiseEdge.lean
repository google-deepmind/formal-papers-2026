/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianNoiseSupportIdentification
public import Papers.arxiv_2612_50207.GaussianNoiseContinuousCalculus
public import Papers.arxiv_2612_50207.GaussianNoiseExceedance
public import Papers.arxiv_2612_50207.GaussianNoiseCorners
public import Papers.arxiv_2612_50207.NoiseRootPolynomialNorm
import Mathlib.Tactic

/-! # Noise roots above the candidate bulk edge in the original Gaussian model -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix Filter MeasureTheory ProbabilityTheory
open scoped Topology

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n + 1) ⊕ Fin (q n + 1)

/-- At any fixed dimension bound D strictly above the limiting total aspect
ratio, equality with the corresponding explicit threshold is allowed. -/
theorem PairedBulkRestoration.noise_upper_tail_of_explicit_bound {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {T : Bool → ∀ n, Ω n → Matrix (Fin n) (J n) ℝ}
    {ρ : ℝ} (B : PairedBulkRestoration P T ρ) {g k x y t D : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k))
    (hD : g+k < D) (ht : 1-min x y / (max x y + (gaussianDesignBound D 1)^2) ≤ t) (c : Bool) :
    Tendsto (fun n ↦ P n {ω | ¬ BulkExterior n x y t 0 (B.noise c n ω)}) atTop (𝓝 0) := by
  obtain ⟨_, h⟩ := B.noise_margin_at_one_of_aspect_bound hg hk hx hy hp hq hD
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h c) (fun _ ↦ zero_le)
  intro n
  apply measure_mono
  intro ω hbad hgood
  apply hbad
  intro j
  exact (add_zero _).le.trans ((le_sub_iff_add_le.mpr (hgood j)).trans ht)

/-- Taking dimension bounds down to the limiting total aspect ratio improves
the unconditional range of fixed thresholds for the largest root. -/
theorem PairedBulkRestoration.noise_upper_tail_above_gaussian_bound {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {T : Bool → ∀ n, Ω n → Matrix (Fin n) (J n) ℝ}
    {ρ : ℝ} (B : PairedBulkRestoration P T ρ) {g k x y t : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k))
    (ht : 1-min x y / (max x y + (gaussianDesignBound (g+k) 1)^2) < t) (c : Bool) :
    Tendsto (fun n ↦ P n {ω | ¬ BulkExterior n x y t 0 (B.noise c n ω)}) atTop (𝓝 0) := by
  let b (D : ℝ) := 1-min x y / (max x y + (gaussianDesignBound D 1)^2)
  have hd : max x y + (gaussianDesignBound (g+k) 1)^2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (hx.trans_le (le_max_left ..)) (sq_nonneg _)).ne'
  have hb : ContinuousAt b (g+k) := by
    have hden : ContinuousAt (fun D : ℝ ↦ max x y + (gaussianDesignBound D 1)^2) (g+k) := by
      unfold gaussianDesignBound
      fun_prop
    unfold b
    exact continuousAt_const.sub (continuousAt_const.div hden hd)
  have hnear : ∀ᶠ D in 𝓝[>] (g+k), b D < t :=
    (hb.tendsto.eventually_lt_const ht).filter_mono nhdsWithin_le_nhds
  obtain ⟨D,hDt,hD⟩ := (hnear.and self_mem_nhdsWithin).exists
  exact B.noise_upper_tail_of_explicit_bound hg hk hx hy hp hq hD hDt.le c

/-- In the Gaussian one-pair model the count above e+η is o_P(n) for every
fixed η>0. Excluding even a single such root follows from strong convergence
of the continuous functional calculus for the canonical Gaussian noise matrices.
The candidate edge does not occur in this extra hypothesis.
The explicit norm bound suffices on its own when e+η exceeds 1−δ. -/
theorem gaussian_paired_noise_root_count_and_upper_tail (P : ∀ n, Measure (Ω n))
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
        let M := gaussianDesignBound (g+k) 1
        let δ := min x y / (max x y + M^2)
        ∀ η > 0, ∀ c,
          TendsToZeroInProbability P (fun n ω ↦ bulkRootCountDiv n (B.noise c n ω) x y (e+η)) ∧
          ((1-δ < e+η ∨ StandardGaussianRidgeContinuousCalculus g k x y) →
            Tendsto (fun n ↦ P n {ω | ¬ BulkExterior n x y (e+η) 0 (B.noise c n ω)})
              atTop (𝓝 0)) := by
  obtain ⟨B⟩ := gaussian_paired_bulk_restoration P R μ u v hu hv hρ hi hl
  refine ⟨B, ?_⟩
  intro g k x y hg hk hx hy hp hq e M δ η hη c
  refine ⟨B.noise_root_count_above_edge hg hk hx hy hp hq c hη, ?_⟩
  rintro (ht | hsupport)
  · exact B.noise_upper_tail_above_gaussian_bound hg hk hx hy hp hq ht c
  · exact B.noise_edge_of_standard hg hk hx hy hp hq (hsupport.upperEdge hg hk hx hy) c η hη

/-- Under the canonical Gaussian upper-edge estimate, the probability that either
centering convention has a noise root strictly above e+η tends to zero.
Both fits are computed on the same outcome and may be dependent. -/
theorem PairedBulkRestoration.joint_noise_upper_edge_of_standard
    {P : ∀ n, Measure (Ω n)}
    {T : Bool → ∀ n, Ω n → Matrix (Fin n) (J n) ℝ} {ρ : ℝ}
    (B : PairedBulkRestoration P T ρ) {g k x y : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k))
    (h : StandardGaussianRidgeNoiseUpperEdge g k x y) {η : ℝ} (hη : 0 < η) :
    let e := (candidateEdgeValues g k (x,y)).1
    Tendsto (fun n ↦ P n {ω | ∃ c j, e+η < selectedRidgeRoot x y j (bulkGram n (B.noise c n ω))})
      atTop (𝓝 0) := by
  intro e
  let bad (c : Bool) (n : ℕ) := {ω | ¬ BulkExterior n x y (e+η) 0 (B.noise c n ω)}
  have hc (c : Bool) : Tendsto (fun n ↦ P n (bad c n)) atTop (𝓝 0) :=
    B.noise_edge_of_standard hg hk hx hy hp hq h c η hη
  have hb := (hc false).add (hc true)
  rw [zero_add] at hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ ↦ zero_le)
  intro n
  refine (measure_mono (t := bad false n ∪ bad true n) ?_).trans (measure_union_le _ _)
  rintro ω ⟨c,j,hj⟩
  have hexc : ω ∈ bad c n := fun hgood ↦
    (not_lt_of_ge (by simpa only [add_zero] using hgood j)) hj
  cases c
  · exact Or.inl hexc
  · exact Or.inr hexc

/-- A common limiting measure for weighted traces and continuous spectral
norms suffices for the joint Gaussian upper edge. -/
theorem PairedBulkRestoration.joint_noise_upper_edge_of_continuous_calculus
    {P : ∀ n, Measure (Ω n)}
    {T : Bool → ∀ n, Ω n → Matrix (Fin n) (J n) ℝ} {ρ : ℝ}
    (B : PairedBulkRestoration P T ρ) {g k x y : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k))
    (h : StandardGaussianRidgeContinuousCalculus g k x y) {η : ℝ} (hη : 0 < η) :
    let e := (candidateEdgeValues g k (x,y)).1
    Tendsto (fun n ↦ P n {ω | ∃ c j, e+η < selectedRidgeRoot x y j (bulkGram n (B.noise c n ω))})
      atTop (𝓝 0) :=
  B.joint_noise_upper_edge_of_standard hg hk hx hy hp hq (h.upperEdge hg hk hx hy) hη

/-- Ordinary empirical trace convergence and norm convergence for the single
affine test d ↦ 1+d suffice for both centering conventions. -/
theorem PairedBulkRestoration.joint_noise_upper_edge_of_weak_trace_and_affine_norm
    {P : ∀ n, Measure (Ω n)}
    {T : Bool → ∀ n, Ω n → Matrix (Fin n) (J n) ℝ} {ρ : ℝ}
    (B : PairedBulkRestoration P T ρ) {g k x y : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k))
    (h : StandardGaussianRidgeWeakTraceAndAffineNorm g k x y) {η : ℝ} (hη : 0 < η) :
    let e := (candidateEdgeValues g k (x,y)).1
    Tendsto (fun n ↦ P n {ω | ∃ c j, e+η < selectedRidgeRoot x y j (bulkGram n (B.noise c n ω))})
      atTop (𝓝 0) :=
  B.joint_noise_upper_edge_of_standard hg hk hx hy hp hq (h.upperEdge hg hk hx hy) hη

/-- The polynomial input for standard Gaussian noise. For each fixed shift,
translate the ordinary eigenvalues of C−sB by a constant M that bounds them
in absolute value with probability tending to one. The normalized powers have
limiting moments, and the limit of their kth roots controls the sample norm.
All the matrices here are quadratic in the Gaussian design. -/
def StandardGaussianShiftedPencilMoments (g k x y : ℝ) : Prop :=
  ∀ p q : ℕ → ℕ, Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g) →
    Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k) → ∀ s > (0:ℝ),
    let P (n : ℕ) : Measure ((Fin n × (Fin (p n) ⊕ Fin (q n))) → ℝ) :=
      Measure.pi fun _ ↦ gaussianReal 0 1
    let u (n : ℕ) (z : (Fin n × (Fin (p n) ⊕ Fin (q n))) → ℝ) :=
      bulkDifferenceEigenvalue n (fun i l ↦ z (i,l)) x y s
    ∃ M > (0:ℝ), ∃ (L : ℝ) (a : ℕ → ℝ),
      Tendsto (fun n ↦ P n {z | ∃ i, M < |u n z i|}) atTop (𝓝 0) ∧
      (∀ j, 0 ≤ a j) ∧
      (∀ j, TendsToZeroInProbability P (fun n z ↦
        (∑ i, (M + u n z i)^j) / (Fintype.card (Fin (p n) ⊕ Fin (q n)) : ℝ) - a j)) ∧
      Tendsto (fun j : ℕ ↦ (a j)^((j:ℝ)⁻¹)) atTop (𝓝 L) ∧
      ∀ h > 0, Tendsto (fun n ↦ P n {z | ∃ i, L+h < |M+u n z i|}) atTop (𝓝 0)

private theorem count_over_dimension_of_count_over_rows {P : ∀ n, Measure (Ω n)}
    (d : ℕ → ℕ) (N : ∀ n, Ω n → ℕ) {γ : ℝ} (hγ : 0 < γ)
    (hd : Tendsto (fun n ↦ (d n : ℝ)/n) atTop (𝓝 γ))
    (hc : TendsToZeroInProbability P (fun n ω ↦ (N n ω : ℝ)/n)) :
    TendsToZeroInProbability P (fun n ω ↦ (N n ω : ℝ)/d n) := by
  intro ε hε
  have hθ := half_pos hγ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hc _ (mul_pos hε hθ))
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hd.eventually_const_lt (half_lt_self hγ), eventually_gt_atTop (0:ℕ)] with n hn hn₀
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn₀
  have hdim : γ/2*n < (d n:ℝ) := (lt_div_iff₀ hn').mp hn
  have hdp : 0 < (d n:ℝ) := (mul_pos hθ hn').trans hdim
  apply measure_mono
  intro ω hω
  change ε ≤ |(N n ω : ℝ)/d n| at hω
  change ε*(γ/2) ≤ |(N n ω : ℝ)/n|
  rw [abs_of_nonneg (by positivity)] at hω ⊢
  apply (le_div_iff₀ hn').mpr
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hdim.le hε.le).trans ((le_div_iff₀ hdp).mp hω)

/-- Strong convergence for translates of a quadratic Gaussian pencil suffices
to exclude even one ridge root above the candidate edge. -/
theorem StandardGaussianShiftedPencilMoments.upperEdge {g k x y : ℝ}
    (h : StandardGaussianShiftedPencilMoments g k x y) (hg : 0 < g) (hk : 0 < k)
    (hx : 0 < x) (hy : 0 < y) : StandardGaussianRidgeNoiseUpperEdge g k x y := by
  classical
  intro p q hp hq η hη
  let e := (candidateEdgeValues g k (x,y)).1
  let s := e+η/2
  let P (n : ℕ) : Measure ((Fin n × (Fin (p n) ⊕ Fin (q n))) → ℝ) :=
    Measure.pi fun _ ↦ gaussianReal 0 1
  let W (n : ℕ) (z : (Fin n × (Fin (p n) ⊕ Fin (q n))) → ℝ) (i : Fin n)
      (l : Fin (p n) ⊕ Fin (q n)) := z (i,l)
  let v (n : ℕ) (z : (Fin n × (Fin (p n) ⊕ Fin (q n))) → ℝ) :=
    bulkDifferenceEigenvalue n (W n z) x y s
  have hs : 0 < s := add_pos (candidateEdgeValues_spec (p := (x,y)) hg hk hx hy).1.1 (half_pos hη)
  obtain ⟨M,hM,L,a,hb,ha,htr,hfaith,hnorm⟩ := h p q hp hq s hs
  let N (n : ℕ) (z : (Fin n × (Fin (p n) ⊕ Fin (q n))) → ℝ) :=
    (Finset.univ.filter fun j ↦ s < selectedRidgeRoot x y j (bulkGram n (W n z))).card
  have hc : TendsToZeroInProbability P (fun n z ↦ (N n z : ℝ)/n) :=
    standardGaussian_noise_root_count_above_edge p q hg hk hx hy hp hq (half_pos hη)
  have hdim : Tendsto (fun n ↦ (Fintype.card (Fin (p n) ⊕ Fin (q n)) : ℝ)/n)
      atTop (𝓝 (g+k)) := by
    simpa only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, add_div] using hp.add hq
  have hf := count_over_dimension_of_count_over_rows _ N (add_pos hg hk) hdim hc
  have hc' (n) (z) : (Finset.univ.filter fun j ↦ 0 < v n z j).card = N n z := by
    dsimp only [N, v]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, bulkDifferenceEigenvalue_pos_iff n (W n z) hx hy s]
  have hgap := mul_pos (half_pos hη) (lt_min hx hy)
  have hupper := upper_tail_of_vanishing_positive_fraction P v hM hb
    (by simpa only [hc', Fintype.card_fin] using hf) a ha
    (by simpa only [Fintype.card_fin] using htr) hfaith hnorm _ hgap
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun _ ↦ zero_le)
  intro n
  apply measure_mono
  rintro z ⟨j,hj⟩
  have hroot : s+η/2 < selectedRidgeRoot x y j (bulkGram n (W n z)) := by
    change e+η < selectedRidgeRoot x y j (bulkGram n (W n z)) at hj
    dsimp [s]
    linarith
  exact ⟨j,bulkDifferenceEigenvalue_gt_of_root_gt n (W n z) hx hy s (half_pos hη).le j hroot⟩

/-- On one Gaussian sample, the probability of any noise root above e+η
under either centering convention tends to zero under the polynomial
trace and norm input for a single standard Gaussian experiment. -/
theorem gaussian_paired_noise_upper_edge_of_polynomial_moments (P : ∀ n, Measure (Ω n))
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
        StandardGaussianShiftedPencilMoments g k x y →
        let e := (candidateEdgeValues g k (x,y)).1
        ∀ η > 0, Tendsto (fun n ↦ P n {ω | ∃ c j,
          e+η < selectedRidgeRoot x y j (bulkGram n (B.noise c n ω))}) atTop (𝓝 0) := by
  obtain ⟨B⟩ := gaussian_paired_bulk_restoration P R μ u v hu hv hρ hi hl
  refine ⟨B, ?_⟩
  intro g k x y hg hk hx hy hp hq h _ η hη
  exact B.joint_noise_upper_edge_of_standard hg hk hx hy hp hq (h.upperEdge hg hk hx hy) hη

end Papers.arxiv_2612_50207.SphericalDesign
