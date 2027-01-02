/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.ShiftedGOEConvergence
public import Papers.arxiv_2612_50207.FaithfulTraceMoments
public import Papers.arxiv_2612_50207.GaussianPolynomialMomentTransfer
public import Papers.arxiv_2612_50207.GaussianSubunitSchurLimit
import Mathlib.Tactic

/-! # The sharp Gaussian noise upper bound from GOE strong convergence -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology Matrix.Norms.L2Operator ComplexOrder

private theorem upper_tail_of_convergence {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (Y : ∀ n, Ω n → ℝ) {L : ℝ}
    (h : TendsToZeroInProbability P (fun n z ↦ Y n z - L)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n ↦ P n {z | L + ε < Y n z}) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε) (fun _ ↦ zero_le)
  intro n
  apply measure_mono
  intro z hz
  change L + ε < Y n z at hz
  change ε ≤ |Y n z - L|
  exact (by linarith : ε ≤ Y n z - L).trans (le_abs_self _)

/-- A single limiting tracial algebra controls every translated trace moment
and both norm tails of the feature pencil. Its faithful trace identifies the
limit of the moment roots with the norm of the same positive element. -/
theorem FanSunWangGOEPolynomialConvergence.ambientTranslatedLimits
    (h : FanSunWangGOEPolynomialConvergence) {g k x y : ℝ} (hg : 0 < g) (hk : 0 < k) :
    GaussianAmbientTranslatedLimits g k x y := by
  classical
  intro p q hp hq s _ μ H
  obtain ⟨T, hT⟩ := h.shiftedTuple hg hk p q hp hq x y s
  let ev := FreeAlgebra.lift ℝ T.letter
  let U := ev (shiftedDifferencePolynomial s)
  let M := ‖U‖ + 1
  let Q := shiftedPositivePolynomial s M
  let X := ev Q
  let φ := Complex.reCLM.toLinearMap.comp (T.trace.restrictScalars ℝ)
  have hreal := realPart_faithfulState T.trace T.positive T.normalized T.faithful
  have hmono : Monotone φ := hreal.1
  have hX : 0 ≤ X := by
    change 0 ≤ FreeAlgebra.lift ℝ T.letter (shiftedPositivePolynomial s M)
    simp only [shiftedPositivePolynomial, map_mul, map_add, AlgHom.commutes]
    exact corner_translate_nonneg _ _ (shiftedFeatureProjection_isSelfAdjoint _ T.selfAdjoint)
      (shiftedDifferencePolynomial_isSelfAdjoint s _ T.selfAdjoint)
  let A (n : ℕ) (z : GOENoiseCoordinates n (p n) (q n)) :=
    FreeAlgebra.lift ℝ (shiftedGOETuple n (normalizedGaussianSymmetric z) x y s)
  have hU (n) (z : GOENoiseCoordinates n (p n) (q n)) :
      A n z (shiftedDifferencePolynomial s) = padNoiseFeature n (H n z) :=
    shiftedDifferencePolynomial_eval n _ (normalizedGaussianSymmetric_isHermitian z) x y s
  have hQ (n) (z : GOENoiseCoordinates n (p n) (q n)) :
      A n z Q = padNoiseFeature n (M • 1 + H n z) :=
    shiftedPositivePolynomial_eval n _ (normalizedGaussianSymmetric_isHermitian z) x y s M
  have hpower (j : ℕ) (hj : 0 < j) (n) (z : GOENoiseCoordinates n (p n) (q n)) :
      A n z (Q^j) = padNoiseFeature n ((M • 1 + H n z)^j) :=
    shiftedPositivePolynomial_pow_eval n _ (normalizedGaussianSymmetric_isHermitian z) x y s M j hj
  refine ⟨M, add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one, ‖X‖,
    fun j ↦ φ (X^j), ?_, ?_, ?_, faithfulState_momentRoots_tendsto φ hmono hreal.2.2 X hX, ?_⟩
  · have hn : TendsToZeroInProbability μ (fun n z ↦ ‖A n z (shiftedDifferencePolynomial s)‖ - ‖U‖) :=
      (hT _).2
    simp only [hU] at hn
    exact upper_tail_of_convergence μ _ hn 1 zero_lt_one
  · intro j
    have hpow := cfc_nonneg (a := X) (f := fun t : ℝ ↦ t^j) fun t ht ↦
      pow_nonneg (spectrum_nonneg_of_nonneg hX ht) j
    rw [cfc_pow_id (ha := IsSelfAdjoint.of_nonneg hX)] at hpow
    simpa only [map_zero] using hmono hpow
  · intro j hj
    have ht : TendsToZeroInProbability μ (fun n z ↦ (A n z (Q^j)).trace /
        (Fintype.card (NoiseBlockIndex n (p n) (q n)) : ℝ) - φ (ev (Q^j))) := (hT _).1
    simp only [hpower j hj] at ht
    simpa only [map_pow] using ht
  · intro ε hε
    have hn : TendsToZeroInProbability μ (fun n z ↦ ‖A n z Q‖ - ‖X‖) := (hT _).2
    simp only [hQ] at hn
    exact upper_tail_of_convergence μ _ hn ε hε

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n + 1) ⊕ Fin (q n + 1)

/-- At fixed positive aspect ratios and penalties, the probability that any
noise root of either fit exceeds the candidate edge by a fixed η tends to
zero. The Gaussian strong-convergence theorem is an explicit hypothesis. -/
theorem gaussian_paired_noise_upper_edge_of_fanSunWang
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
        ∀ η > 0, Tendsto (fun n ↦ P n {ω | ∃ c j,
          e+η < selectedRidgeRoot x y j (bulkGram n (B.noise c n ω))}) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := gaussian_paired_noise_upper_edge_of_polynomial_moments P R μ u v hu hv hρ hi hl
  refine ⟨B, ?_⟩
  intro g k x y hg hk hx hy hp hq
  exact hB hg hk hx hy hp hq ((hFSW.ambientTranslatedLimits hg hk).shiftedPencilMoments hg hk)

/-- The sharp upper bound supplies a positive margin at every fixed exterior
shift. Thus both marginal traces, the four effective traces and the empirical
signal Schur complement have their exterior limits under both conventions. -/
theorem gaussian_paired_exterior_limits_of_fanSunWang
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
        ∀ t > (candidateEdgeValues g k (x,y)).1, ∀ c,
          let z := exteriorTracePair g k x y t
          let F := dysonTraceMatrix t z.1 z.2
          let b := -ρ * exteriorScalarInverse g k (x,y) t / (z.1*z.2)
          TendsToZeroInProbability P (fun n ω ↦ dist (bulkResolventTraces n (B.noise c n ω) x y t) z) ∧
          (∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ i j,
            ε ≤ |(effectiveBlock n x y t i j (B.noise c n ω)).trace/n - F i j|}) atTop (𝓝 0)) ∧
          HasExteriorSchurLimit P (fun n ↦ ccaAnalysisRows (R n) (μ n) c) B.rotation
            (fun n ↦ order (p n) (q n)) x y t !![g/z.1,b; b,k/z.2] := by
  obtain ⟨B,hB⟩ := gaussian_paired_noise_upper_edge_of_fanSunWang hFSW P R μ u v hu hv hρ hi hl
  refine ⟨B, ?_⟩
  intro g k x y hg hk hx hy hp hq t ht c z F b
  let e := (candidateEdgeValues g k (x,y)).1
  have he₁ : e < 1 := (candidateEdge_le_gaussianNoiseBound hg hk hx hy).trans_lt
    (sub_lt_self _ (B.noise_margin_at_one hg hk hx hy hp hq).1)
  let η := (min t 1 - e)/2
  have hm : e < min t 1 := lt_min ht he₁
  have hη : 0 < η := half_pos (sub_pos.mpr hm)
  let δ := 1-(e+η)
  have hcut : e+η < min t 1 := by dsimp only [η]; linarith only [hm]
  have hδ : 0 < δ := sub_pos.mpr (hcut.trans_le (min_le_right ..))
  have htδ : 1-δ < t := by dsimp only [δ]; linarith only [hcut.trans_le (min_le_left t 1)]
  have hgap : Tendsto (fun n ↦ P n {ω | ¬ BulkExterior n x y 1 δ (B.noise c n ω)}) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hB hg hk hx hy hp hq η hη) (fun _ ↦ zero_le)
    intro n
    apply measure_mono
    intro ω hbad
    by_contra hall
    apply hbad
    intro j
    have hj : selectedRidgeRoot x y j (bulkGram n (B.noise c n ω)) ≤ e+η :=
      le_of_not_gt fun hh ↦ hall ⟨c,j,hh⟩
    dsimp only [δ]
    linarith
  have hentry := B.effective_trace_of_noise_margin hg hk hx hy hp hq c hδ hgap htδ ht
  refine ⟨B.trace_convergence_of_noise_margin hg hk hx hy hp hq c hδ hgap htδ ht,
    fun ε hε ↦ four_trace_tails P _ hentry hε, ?_⟩
  rw [← exteriorSchur_eq hg hk hx hy ht ρ]
  apply B.schur_limit_of_bulk_limits hρ.le hg hk hx hy hp hq c (sub_pos.mpr htδ)
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgap (fun _ ↦ zero_le)
    intro n
    apply measure_mono
    intro ω hbad hgood
    apply hbad
    intro j
    have hj := hgood j
    linarith
  · intro i j ε hε
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hentry i j ε hε)
      (fun _ ↦ zero_le) (fun _ ↦ measure_mono fun _ hw ↦ hw.2)

end Papers.arxiv_2612_50207.SphericalDesign
