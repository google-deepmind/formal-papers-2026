module

/-
Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0).
-/

public import Papers.arxiv_2610_40510.GraphTruncationAnalytic
public import Papers.arxiv_2610_40510.LocalCycleMoments
public import Papers.arxiv_2610_40510.LocalMoments
public import Papers.arxiv_2610_40510.PhaseTransitionsCore

import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Positive-Parameter Graph Truncation to RSSC Bridge (Section 4.3 & Section 5.3)

Wires `LocalMoments` (Lemma 5.5(1)–(2)), `LocalCycleMoments` (Lemma 5.5(3) and `(B4)`),
`GraphTruncationAnalytic` (Lemma 4.21), and `TruncationToZeroFree` (Theorem 5.1) together for the
hardcore model (`α ∈ (0, 1/2)`) and the positive-parameter antiferromagnetic Potts model
(`β ∈ (0, 1)`, `q ≥ 2`), while providing the shared truncation-to-RSSC builder consumed by
`GraphTruncationRSSC` at the proper-coloring endpoint `t = 0`:

* `PlantedOverlapExpHyp`: exponential two-replica planted overlap concentration matching the
  conclusion of `exponential_overlap_of_revealed_entropy` (Lemma 5.6).
* `rsscBuildTruncatedRSSCDataOfTruncation`: builds `TruncatedRSSCData bk d t_c` from Lemma 4.21
  truncation estimates, `LocalProfileMomentsProp`, `(B3)`/`hdelta_ne`, and real-line kernel data.
* `hardcore_truncation_and_zero_free_of_overlap`, `potts_pos_truncation_and_zero_free_of_overlap`:
  Lemma 4.21 (`eq:holomorphic-truncation`) and Theorem 5.1 pointwise zero-freeness.
-/

public section

namespace Papers.arxiv_2610_40510

open Complex Filter Matrix MeasureTheory Metric ProbabilityTheory Set Topology
open PaperLib.Probability.Combinatorics.BollobasWormaldShortCycles
open scoped BigOperators ENNReal Finset Matrix Kronecker ProbabilityTheory

/-! ### 1. Overlap Hypothesis and Shared Truncation-to-RSSC Infrastructure -/

section GenericTruncationRSSC

/-- Exponential two-replica overlap concentration under the planted law `ℚ_n` (Lemma 5.6,
`lem:exponential-overlap`), matching the conclusion of `exponential_overlap_of_revealed_entropy`
verbatim. -/
@[expose] def PlantedOverlapExpHyp {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] (bk : BetheKernel Ω) (d : ℕ) (t : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η →
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ n : ℕ, n₀ ≤ n → Even (d * n) →
        ∫ y, (∑ σ : Fin n → Ω, ∑ σ' : Fin n → Ω,
          partialGibbsProb bk y.1 t σ * partialGibbsProb bk y.1 t σ' *
            if ∃ a b : Ω, η < |empiricalOverlap σ σ' a b -
              (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) b).re| then (1 : ℝ) else 0)
          ∂plantedMeasure d n bk t ≤ Real.exp (-c * (n : ℝ))

/-- Packaged output of `LocalProfileMomentsProp` on an open overlap box `B`. -/
structure LocalMomentsPkg {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (bk : BetheKernel Ω) (d : ℕ) (U₀ : Set ℂ) (t₀ : ℝ) (B : Set (Ω → Ω → ℝ)) where
  /-- Radius `r₀ > 0` of the local-moment disk `ball t₀ r₀`. -/
  r₀ : ℝ
  /-- Holomorphic square root of `det(I - (d - 1) R_z)`. -/
  sqrtDetR₁ : ℂ → ℂ
  /-- Holomorphic square root of `det(I - (d - 1) (R_z ⊗ R_w))`. -/
  sqrtDetTensor : ℂ × ℂ → ℂ
  /-- Positivity of `r₀`. -/
  hr₀ : 0 < r₀
  /-- Inclusion `ball t₀ r₀ ⊆ U₀`. -/
  hr₀_U₀ : Metric.ball (t₀ : ℂ) r₀ ⊆ U₀
  /-- Holomorphicity of `sqrtDetR₁` on `ball t₀ r₀`. -/
  hsqrtR₁_diff : DifferentiableOn ℂ sqrtDetR₁ (Metric.ball (t₀ : ℂ) r₀)
  /-- Holomorphicity of `sqrtDetTensor` on `ball t₀ r₀ ×ˢ ball t₀ r₀`. -/
  hsqrtT_diff : DifferentiableOn ℂ sqrtDetTensor
    (Metric.ball (t₀ : ℂ) r₀ ×ˢ Metric.ball (t₀ : ℂ) r₀)
  /-- Positive real part and nonvanishing of `sqrtDetR₁`. -/
  hsqrtR₁_pos : ∀ z ∈ Metric.ball (t₀ : ℂ) r₀, 0 < (sqrtDetR₁ z).re ∧ sqrtDetR₁ z ≠ 0
  /-- Positive real part and nonvanishing of `sqrtDetTensor`. -/
  hsqrtT_pos : ∀ p ∈ Metric.ball (t₀ : ℂ) r₀ ×ˢ Metric.ball (t₀ : ℂ) r₀,
    0 < (sqrtDetTensor p).re ∧ sqrtDetTensor p ≠ 0
  /-- Square identity for `sqrtDetTensor`. -/
  hsqrtT_sq : ∀ p ∈ Metric.ball (t₀ : ℂ) r₀ ×ˢ Metric.ball (t₀ : ℂ) r₀,
    sqrtDetTensor p ^ 2 = (1 - ((d : ℂ) - 1) • tensorCenteredKernel bk p.1 p.2).det
  /-- Locally uniform convergence of `cmFirstMoment` to `(sqrtDetR₁ z)⁻¹`. -/
  hfirst_lim : TendstoLocallyUniformlyOn (cmFirstMoment d · bk) (fun z ↦ (sqrtDetR₁ z)⁻¹)
    (atTop ⊓ Filter.principal {n | Even (d * n)}) (Metric.ball (t₀ : ℂ) r₀)
  /-- Eventual nonvanishing of `cmFirstMoment` on compact subsets. -/
  hfirst_ne : ∀ K ⊆ Metric.ball (t₀ : ℂ) r₀, IsCompact K →
    ∀ᶠ n in atTop ⊓ Filter.principal {n | Even (d * n)},
      ∀ z ∈ K, cmFirstMoment d n bk z ≠ 0
  /-- Locally uniform convergence of the local second-moment ratio to `(sqrtDetTensor p)⁻¹`. -/
  hratio_lim : TendstoLocallyUniformlyOn
    (fun n (p : ℂ × ℂ) ↦ cmLocalSecondMoment d n bk B p.1 p.2 /
      (cmFirstMoment d n bk p.1 * cmFirstMoment d n bk p.2))
    (fun p ↦ (sqrtDetTensor p)⁻¹)
    (atTop ⊓ Filter.principal {n | Even (d * n)})
    (Metric.ball (t₀ : ℂ) r₀ ×ˢ Metric.ball (t₀ : ℂ) r₀)

/-- Three holomorphic truncation inequalities of Lemma 4.21 on `ball t₀ r`. -/
@[expose] def HasTruncBounds {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (bk : BetheKernel Ω) (d : ℕ) (B : Set (Ω → Ω → ℝ))
    (E : ∀ n, Set (RegPairing d n)) (t₀ r γ M_a : ℝ) : Prop :=
  ∀ᶠ n : ℕ in admissibleFilter d,
    ∀ z ∈ Metric.ball (t₀ : ℂ) r, ∀ w ∈ Metric.ball (t₀ : ℂ) r,
      ‖(∫ g, truncatedPartitionFn bk (E n) g z ∂cmMeasure d n) - cmFirstMoment d n bk z‖ ≤
        M_a * Real.exp (-γ * (n : ℝ)) * ‖cmFirstMoment d n bk z‖ ∧
      ‖(∫ g, truncatedPartitionFn bk (E n) g z * truncatedPartitionFn bk (E n) g w
            ∂cmMeasure d n) - cmLocalSecondMoment d n bk B z w‖ ≤
        M_a ^ 2 * Real.exp (-γ * (n : ℝ)) * ‖cmFirstMoment d n bk z * cmFirstMoment d n bk w‖ ∧
      ‖open scoped Classical in
        ∫ g, (if g ∈ E n then
          normPartitionFnPairing bk g z * normPartitionFnPairing bk g w -
            localSecondMomentPairing bk B g z w else 0) ∂cmMeasure d n‖ ≤
        M_a ^ 2 * Real.exp (-γ * (n : ℝ)) * ‖cmFirstMoment d n bk z * cmFirstMoment d n bk w‖

/-- Real-line kernel regularity data at a real parameter `s`. -/
@[expose] def RealKernelAt {Ω : Type*} [Fintype Ω]
    (bk : BetheKernel Ω) (d : ℕ) (s : ℝ) : Prop :=
  ∃ (π₀ : Ω → ℝ) (P₀ : Matrix Ω Ω ℝ),
    (∀ a b : Ω, bk.P (s : ℂ) a b = (P₀ a b : ℂ)) ∧
    (∀ a b : Ω, 0 ≤ P₀ a b) ∧ (∀ a : Ω, 0 < π₀ a) ∧ (∑ a : Ω, π₀ a = 1) ∧
    P₀.IsSymm ∧ (∀ a : Ω, ∑ b : Ω, P₀ a b = π₀ a) ∧
    (∀ κ : ℝ, IsNonconstantEigenvalue bk (s : ℂ) (κ : ℂ) → κ ≤ 0) ∧
    StrictKS bk d s

private lemma admissibleFilter_neBot_rssc {d : ℕ} (hd : 3 ≤ d) : (admissibleFilter d).NeBot :=
  (Filter.atTop_neBot.map _).mono (admissibleSeq_tendsto hd)

/-- Norm of a nonnegative real complex number equals its real part. -/
theorem rssc_complex_norm_eq_re {z : ℂ} (him : z.im = 0) (hre : 0 ≤ z.re) : ‖z‖ = z.re := by
  have hz : z = (z.re : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im, him])
  conv_lhs => rw [hz]
  rw [Complex.norm_real, Real.norm_of_nonneg hre]

private lemma SafeBetheKernel.partialFirstMoment_pos_rssc {d n : ℕ} (heven : Even (d * n))
    {Ω : Type*} [Fintype Ω] {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t) :
    0 < partialFirstMoment d n (d * n / 2) bk t := by
  have hj : 2 * (d * n / 2) ≤ d * n := by rcases heven with ⟨k, hk'⟩; omega
  have : IsProbabilityMeasure (cmPartialMeasure d n (d * n / 2)) :=
    isProbabilityMeasure_cmPartialMeasure hj
  rw [partialFirstMoment, integral_fintype Integrable.of_finite]
  have hsum1 : ∑ g : RegPairing d n, (cmPartialMeasure d n (d * n / 2)).real {g} = 1 := by simp
  have hex : ∃ g₀ : RegPairing d n, 0 < (cmPartialMeasure d n (d * n / 2)).real {g₀} := by
    by_contra hall; push Not at hall
    have h0 : ∑ g : RegPairing d n, (cmPartialMeasure d n (d * n / 2)).real {g} = 0 :=
      Finset.sum_eq_zero fun g _ ↦ le_antisymm (hall g) measureReal_nonneg
    linarith
  rcases hex with ⟨g₀, hg₀⟩
  exact (mul_pos hg₀ (hk.partialPartitionFn_pos g₀)).trans_le (Finset.single_le_sum
    (fun g _ ↦ mul_nonneg measureReal_nonneg (hk.partialPartitionFn_pos g).le) (Finset.mem_univ g₀))

/-- Bridges planted one-replica non-`B` overlap mass to the two-replica planted overlap tail. -/
theorem rssc_planted_nonB_overlap_le_two_replica {d n : ℕ} (heven : Even (d * n))
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {bk : BetheKernel Ω} {x : ℝ} (hk : SafeBetheKernel bk x) (B : Set (Ω → Ω → ℝ)) {η : ℝ}
    (hB_sub : ∀ ρ : Ω → Ω → ℝ, ρ ∉ B →
      ∃ a b : Ω, η < |ρ a b - (bk.π (x : ℂ) a).re * (bk.π (x : ℂ) b).re|) :
    (open scoped Classical in
      ∫ y, (∑ τ : Fin n → Ω,
        if empiricalOverlap y.2 τ ∉ B then partialGibbsProb bk y.1 x τ else 0)
        ∂plantedMeasure d n bk x) ≤
      ∫ y, (∑ σ : Fin n → Ω, ∑ σ' : Fin n → Ω,
        partialGibbsProb bk y.1 x σ * partialGibbsProb bk y.1 x σ' *
          if ∃ a b : Ω, η < |empiricalOverlap σ σ' a b -
            (bk.π (x : ℂ) a).re * (bk.π (x : ℂ) b).re| then (1 : ℝ) else 0)
        ∂plantedMeasure d n bk x := by
  classical
  have ha_pos := hk.partialFirstMoment_pos_rssc heven
  have : IsProbabilityMeasure (plantedMeasure d n bk x) :=
    isProbabilityMeasure_plantedPartialMeasure hk.π_nonneg hk.M_nonneg ha_pos
  have hμ_nn : ∀ (g : RegPairing d n) (σ : Fin n → Ω), 0 ≤ partialGibbsProb bk g x σ := fun g σ ↦ by
    have hZ := hk.partialPartitionFn_pos g
    simp only [partialGibbsProb, hZ.ne', ↓reduceIte]
    exact div_nonneg (hk.partialConfigWeight_nonneg g σ) hZ.le
  rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun g _ ↦ ?_
  have hZ_pos := hk.partialPartitionFn_pos g
  simp_rw [smul_eq_mul, plantedMeasure,
    plantedPartialMeasure_real_singleton hk.π_nonneg hk.M_nonneg ha_pos]
  let wG : ℝ := (cmPartialMeasure d n (d * n / 2)).real {g} *
    partialPartitionFn bk g x / partialFirstMoment d n (d * n / 2) bk x
  have hsing : ∀ σ : Fin n → Ω,
      (cmPartialMeasure d n (d * n / 2)).real {g} * partialConfigWeight bk g x σ /
        partialFirstMoment d n (d * n / 2) bk x = wG * partialGibbsProb bk g x σ := fun σ ↦ by
    dsimp only [wG]; simp only [partialGibbsProb, hZ_pos.ne', ↓reduceIte]
    field_simp [hZ_pos.ne', ha_pos.ne']
  let rhsSum : ℝ := ∑ σ₁ : Fin n → Ω, ∑ σ₂ : Fin n → Ω,
    partialGibbsProb bk g x σ₁ * partialGibbsProb bk g x σ₂ *
      (if ∃ a b : Ω, η < |empiricalOverlap σ₁ σ₂ a b -
        (bk.π (x : ℂ) a).re * (bk.π (x : ℂ) b).re| then (1 : ℝ) else 0)
  have hlhs : ∑ σ : Fin n → Ω,
        (cmPartialMeasure d n (d * n / 2)).real {g} * partialConfigWeight bk g x σ /
          partialFirstMoment d n (d * n / 2) bk x *
          ∑ τ : Fin n → Ω, (if empiricalOverlap σ τ ∉ B then partialGibbsProb bk g x τ else 0) =
      wG * ∑ σ : Fin n → Ω, ∑ τ : Fin n → Ω,
        partialGibbsProb bk g x σ * partialGibbsProb bk g x τ *
          (if empiricalOverlap σ τ ∉ B then (1 : ℝ) else 0) := by
    simp_rw [hsing, mul_assoc]; rw [← Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun τ _ ↦ ?_; split_ifs <;> ring
  have hrhs : ∑ σ : Fin n → Ω,
        (cmPartialMeasure d n (d * n / 2)).real {g} * partialConfigWeight bk g x σ /
          partialFirstMoment d n (d * n / 2) bk x * rhsSum = wG * rhsSum := by
    rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.mul_sum]; rfl
  change _ ≤ ∑ σ : Fin n → Ω,
    (cmPartialMeasure d n (d * n / 2)).real {g} * partialConfigWeight bk g x σ /
      partialFirstMoment d n (d * n / 2) bk x * rhsSum
  rw [hlhs, hrhs]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ Finset.sum_le_sum fun σ' _ ↦
    mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hμ_nn g σ) (hμ_nn g σ')))
    (div_nonneg (mul_nonneg measureReal_nonneg hZ_pos.le) ha_pos.le)
  by_cases hmem : empiricalOverlap σ σ' ∈ B
  · simp only [hmem, not_true_eq_false, ↓reduceIte]; split_ifs <;> norm_num
  · have hex := hB_sub (empiricalOverlap σ σ') hmem
    simp only [hmem, not_false_eq_true, hex, ↓reduceIte]; exact le_rfl

/-- Extracts an entrywise `η`-margin around `π₀ ⊗ π₀` inside an open overlap box
`openOverlapBox`. -/
theorem rssc_exists_eta_of_mem_openBox {k₂ : ℕ} (hk₂ : 1 ≤ k₂) {Ω : Type*}
    (e₂ : Fin (k₂ + 1) ≃ Ω × Ω) (π₀ : Ω → ℝ) {a b : Fin k₂ → ℝ}
    (hx : (headCoords fun i ↦ π₀ (e₂ i).1 * π₀ (e₂ i).2) ∈ openBox a b) :
    ∃ η : ℝ, 0 < η ∧ ∀ ρ : Ω → Ω → ℝ, ρ ∉ openOverlapBox e₂ a b →
      ∃ p q : Ω, η < |ρ p q - π₀ p * π₀ q| := by
  have hne : (Finset.univ : Finset (Fin k₂)).Nonempty := ⟨⟨0, hk₂⟩, Finset.mem_univ _⟩
  let x₂₀ : Fin k₂ → ℝ := headCoords fun i ↦ π₀ (e₂ i).1 * π₀ (e₂ i).2
  let margin : Fin k₂ → ℝ := fun i ↦ min (x₂₀ i - a i) (b i - x₂₀ i)
  have hm : 0 < Finset.univ.inf' hne margin := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ by
    rcases hx i (Set.mem_univ i) with ⟨hlo, hhi⟩; exact lt_min (by linarith) (by linarith)
  refine ⟨Finset.univ.inf' hne margin / 2, half_pos hm, fun ρ hnot ↦ ?_⟩
  have hex : ∃ i : Fin k₂, ¬ (a i < ρ (e₂ i.castSucc).1 (e₂ i.castSucc).2 ∧
      ρ (e₂ i.castSucc).1 (e₂ i.castSucc).2 < b i) := by
    by_contra hall; push Not at hall; exact hnot fun i _ ↦ hall i
  obtain ⟨i, hi⟩ := hex
  have hmi : Finset.univ.inf' hne margin ≤ margin i := Finset.inf'_le margin (Finset.mem_univ i)
  have hlo_m : Finset.univ.inf' hne margin ≤ x₂₀ i - a i := hmi.trans (min_le_left _ _)
  have hhi_m : Finset.univ.inf' hne margin ≤ b i - x₂₀ i := hmi.trans (min_le_right _ _)
  refine ⟨(e₂ i.castSucc).1, (e₂ i.castSucc).2, ?_⟩
  by_cases hlt : a i < ρ (e₂ i.castSucc).1 (e₂ i.castSucc).2
  · have hge : b i ≤ ρ (e₂ i.castSucc).1 (e₂ i.castSucc).2 := not_lt.mp fun h ↦ hi ⟨hlt, h⟩
    exact (half_lt_self hm).trans_le
      ((by linarith : Finset.univ.inf' hne margin ≤
        ρ (e₂ i.castSucc).1 (e₂ i.castSucc).2 - x₂₀ i).trans (le_abs_self _))
  · have hle : ρ (e₂ i.castSucc).1 (e₂ i.castSucc).2 ≤ a i := not_lt.mp hlt
    exact (half_lt_self hm).trans_le
      ((by linarith : Finset.univ.inf' hne margin ≤
        x₂₀ i - ρ (e₂ i.castSucc).1 (e₂ i.castSucc).2).trans
        (by rw [abs_sub_comm]; exact le_abs_self _))

/-- The empirical overlap matrix of two spin configurations sums to `1` for `n ≥ 1`. -/
theorem rssc_empiricalOverlap_sum_eq_one {n : ℕ} (hn : 1 ≤ n) {Ω : Type*}
    [Fintype Ω] [DecidableEq Ω] (σ τ : Fin n → Ω) :
    ∑ a : Ω, ∑ b : Ω, empiricalOverlap σ τ a b = 1 := by
  simp only [empiricalOverlap, Fintype.card_fin, ← Finset.mul_sum]
  have hsum : ∑ a : Ω, ∑ b : Ω, ∑ v : Fin n, (if σ v = a ∧ τ v = b then (1 : ℝ) else 0) =
      (n : ℝ) := by
    calc ∑ a : Ω, ∑ b : Ω, ∑ v : Fin n, (if σ v = a ∧ τ v = b then (1 : ℝ) else 0)
        = ∑ a : Ω, ∑ v : Fin n, ∑ b : Ω, (if σ v = a ∧ τ v = b then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ v : Fin n, ∑ a : Ω, ∑ b : Ω, (if σ v = a ∧ τ v = b then (1 : ℝ) else 0) :=
          Finset.sum_comm
      _ = ∑ _v : Fin n, (1 : ℝ) := Finset.sum_congr rfl fun v _ ↦ by
          rw [Finset.sum_eq_single (σ v)]
          · simp
          · intro a _ ha; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm ha]
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = (n : ℝ) := by simp
  rw [hsum, one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega))]

/-- Exponential decay `C * exp(-γ * n) → 0` along `admissibleFilter d`. -/
theorem rssc_tendsto_norm_exp_neg_mul_zero {d : ℕ} {C γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun n : ℕ ↦ C * Real.exp (-γ * (n : ℝ))) (admissibleFilter d) (𝓝 0) := by
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-γ * (n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp <| by
      simpa [neg_mul] using
        Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ) tendsto_natCast_atTop_atTop
  rw [admissibleFilter]
  simpa using (hexp.const_mul C).mono_left inf_le_left

private lemma normPartitionFnPairing_star {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω)
    (hP_star : ∀ z : ℂ, ∀ a b : Ω, bk.P (star z) a b = star (bk.P z a b))
    {d n : ℕ} (g : RegPairing d n) (z : ℂ) :
    normPartitionFnPairing bk g (star z) = star (normPartitionFnPairing bk g z) := by
  have hπ_star : ∀ a : Ω, bk.π (star z) a = star (bk.π z a) := fun a ↦ by
    simp only [BetheKernel.π, Complex.star_def, map_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by simpa [Complex.star_def] using hP_star z a b
  have hM_star : ∀ a b : Ω, bk.M (star z) a b = star (bk.M z a b) := fun a b ↦ by
    rw [BetheKernel.M, BetheKernel.M, hP_star, hπ_star, hπ_star]
    simp only [Complex.star_def, map_div₀, map_mul]
  unfold normPartitionFnPairing normConfigWeightPairing
  simp only [Complex.star_def, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [map_mul, map_prod]
  congr 1
  · exact Finset.prod_congr rfl fun v _ ↦ by simpa [Complex.star_def] using hπ_star (σ v)
  · refine Finset.prod_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ x y => simpa [Complex.star_def] using hM_star (σ x.1) (σ y.1)

private lemma cmFirstMoment_star {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω)
    (hP_star : ∀ z : ℂ, ∀ a b : Ω, bk.P (star z) a b = star (bk.P z a b))
    (d n : ℕ) (z : ℂ) :
    cmFirstMoment d n bk (star z) = star (cmFirstMoment d n bk z) := by
  rw [cmFirstMoment, cmFirstMoment, cmMeasure, SimpleGraph.configPairingMeasure_def,
    Finset.integral_uniformOn_finset, Finset.integral_uniformOn_finset, Complex.real_smul,
    Complex.real_smul]
  simp only [Complex.star_def, map_mul, map_sum, Complex.conj_ofReal]
  congr 1
  exact Finset.sum_congr rfl fun g _ ↦ by
    simpa [Complex.star_def] using normPartitionFnPairing_star bk hP_star g z

private lemma truncatedNormZ_star {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω)
    (hP_star : ∀ z : ℂ, ∀ a b : Ω, bk.P (star z) a b = star (bk.P z a b))
    {d n : ℕ} (E : Set (RegPairing d n)) (g : RegPairing d n) (z : ℂ) :
    truncatedNormZ bk E g (star z) = star (truncatedNormZ bk E g z) := by
  unfold truncatedNormZ; split_ifs
  · exact normPartitionFnPairing_star bk hP_star g z
  · simp

/-- Commutes `Complex.ofReal` with integration against `cmMeasure d n`. -/
theorem rssc_integral_cmMeasure_ofReal {d n : ℕ} (f : RegPairing d n → ℝ) :
    ∫ g, (f g : ℂ) ∂cmMeasure d n = ((∫ g, f g ∂cmMeasure d n : ℝ) : ℂ) := by
  simp only [cmMeasure, SimpleGraph.configPairingMeasure_def, Finset.integral_uniformOn_finset,
    Complex.real_smul, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_sum]

private lemma integral_cmMeasure_sub_complex {d n : ℕ} (f h : RegPairing d n → ℂ) :
    (∫ g, f g ∂cmMeasure d n) - (∫ g, h g ∂cmMeasure d n) =
      ∫ g, (f g - h g) ∂cmMeasure d n := by
  simp only [cmMeasure, SimpleGraph.configPairingMeasure_def, Finset.integral_uniformOn_finset,
    Complex.real_smul, Finset.sum_sub_distrib, mul_sub]

/-- Monotonicity of integration against `cmMeasure d n`. -/
theorem rssc_integral_cmMeasure_mono {d n : ℕ} {f h : RegPairing d n → ℝ} (hle : ∀ g, f g ≤ h g) :
    ∫ g, f g ∂cmMeasure d n ≤ ∫ g, h g ∂cmMeasure d n := by
  simp only [cmMeasure, SimpleGraph.configPairingMeasure_def, Finset.integral_uniformOn_finset,
    smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ ↦ hle g) (by positivity)

private lemma cmFirstMoment_real_nonneg_of_P_nonneg {Ω : Type*} [Fintype Ω]
    (bk : BetheKernel Ω) (d n : ℕ) {s : ℝ}
    (hP : ∀ a b : Ω, (bk.P (s : ℂ) a b).im = 0 ∧ 0 ≤ (bk.P (s : ℂ) a b).re)
    (hπ : ∀ a : Ω, 0 < (bk.π (s : ℂ) a).re) :
    (cmFirstMoment d n bk (s : ℂ)).im = 0 ∧ 0 ≤ (cmFirstMoment d n bk (s : ℂ)).re := by
  have hZ : ∀ g : RegPairing d n,
      normPartitionFnPairing bk g (s : ℂ) = ((normPartitionFnPairing bk g (s : ℂ)).re : ℂ) :=
    fun g ↦ Complex.ext rfl (by
      rw [Complex.ofReal_im, (normPartitionFnPairing_real_nonneg_of_P_nonneg bk g hP hπ).1])
  rw [cmFirstMoment, integral_congr_ae (ae_of_all _ hZ), rssc_integral_cmMeasure_ofReal,
    Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, integral_nonneg fun g ↦
    (normPartitionFnPairing_real_nonneg_of_P_nonneg bk g hP hπ).2⟩

private lemma cmLocalSecondMoment_real_nonneg_of_P_nonneg {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (bk : BetheKernel Ω) (d n : ℕ) (B : Set (Ω → Ω → ℝ)) {s : ℝ}
    (hP : ∀ a b : Ω, (bk.P (s : ℂ) a b).im = 0 ∧ 0 ≤ (bk.P (s : ℂ) a b).re)
    (hπ : ∀ a : Ω, 0 < (bk.π (s : ℂ) a).re) :
    (cmLocalSecondMoment d n bk B (s : ℂ) (s : ℂ)).im = 0 ∧
      0 ≤ (cmLocalSecondMoment d n bk B (s : ℂ) (s : ℂ)).re := by
  classical
  have hloc : ∀ g : RegPairing d n,
      (localSecondMomentPairing bk B g (s : ℂ) (s : ℂ)).im = 0 ∧
      0 ≤ (localSecondMomentPairing bk B g (s : ℂ) (s : ℂ)).re := fun g ↦ by
    unfold localSecondMomentPairing; rw [Complex.im_sum, Complex.re_sum]
    refine ⟨Finset.sum_eq_zero fun p _ ↦ ?_, Finset.sum_nonneg fun p _ ↦ ?_⟩
    · have h1 := (normConfigWeightPairing_real_nonneg_of_P_nonneg bk g hP hπ p.1).1
      have h2 := (normConfigWeightPairing_real_nonneg_of_P_nonneg bk g hP hπ p.2).1
      simp [Complex.mul_im, h1, h2]
    · have h1 := normConfigWeightPairing_real_nonneg_of_P_nonneg bk g hP hπ p.1
      have h2 := normConfigWeightPairing_real_nonneg_of_P_nonneg bk g hP hπ p.2
      rw [Complex.mul_re, h1.1, h2.1, mul_zero, sub_zero]; exact mul_nonneg h1.2 h2.2
  have hZ : ∀ g : RegPairing d n,
      localSecondMomentPairing bk B g (s : ℂ) (s : ℂ) =
        ((localSecondMomentPairing bk B g (s : ℂ) (s : ℂ)).re : ℂ) := fun g ↦
    Complex.ext rfl (by rw [Complex.ofReal_im, (hloc g).1])
  rw [cmLocalSecondMoment, integral_congr_ae (ae_of_all _ hZ), rssc_integral_cmMeasure_ofReal,
    Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, integral_nonneg fun g ↦ (hloc g).2⟩

private lemma cycleFactorDelta_im_eq_zero_of_real {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {bk : BetheKernel Ω} {s : ℝ} {π₀ : Ω → ℝ} {P₀ : Matrix Ω Ω ℝ}
    (hP_eq : ∀ a b : Ω, bk.P (s : ℂ) a b = (P₀ a b : ℂ))
    (hrow : ∀ a : Ω, ∑ b : Ω, P₀ a b = π₀ a) (ℓ : ℕ) :
    (cycleFactorDelta bk ℓ (s : ℂ)).im = 0 := by
  have hπC : ∀ a : Ω, bk.π (s : ℂ) a = (π₀ a : ℂ) := fun a ↦ by
    simp only [BetheKernel.π, hP_eq, ← Complex.ofReal_sum, hrow a]
  let K₀ : Matrix Ω Ω ℝ := Matrix.of fun a b ↦ P₀ a b / π₀ a
  have hKmap : bk.KMat (s : ℂ) = K₀.map ((↑) : ℝ → ℂ) := by
    ext a b
    simp only [BetheKernel.KMat, BetheKernel.K, K₀, Matrix.of_apply, Matrix.map_apply, hP_eq, hπC,
      Complex.ofReal_div]
  have hmap_pow : ∀ k : ℕ, (K₀.map ((↑) : ℝ → ℂ)) ^ k = (K₀ ^ k).map ((↑) : ℝ → ℂ) := fun k ↦ by
    induction k with
    | zero => ext a b; by_cases h : a = b <;> simp [h]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]; ext a b
      simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [cycleFactorDelta, hKmap, hmap_pow ℓ]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, Complex.sub_im, Complex.im_sum,
    Complex.ofReal_im, Finset.sum_const_zero, Complex.one_im, sub_self]

/-- Real-cast identification of `det(I - (d - 1)(R_s ⊗ R_s))`. -/
theorem rssc_det_one_sub_tensorCenteredKernel_eq_ofReal {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {bk : BetheKernel Ω} {d : ℕ} {s : ℝ} {π₀ : Ω → ℝ} {P₀ : Matrix Ω Ω ℝ}
    (hP_eq : ∀ a b : Ω, bk.P (s : ℂ) a b = (P₀ a b : ℂ))
    (hrow : ∀ a : Ω, ∑ b : Ω, P₀ a b = π₀ a) :
    (1 - ((d : ℂ) - 1) • tensorCenteredKernel bk (s : ℂ) (s : ℂ)).det =
      ((1 - ((d : ℝ) - 1) •
        (realCenteredKernel π₀ P₀ ⊗ₖ realCenteredKernel π₀ P₀)).det : ℂ) := by
  have hπC : ∀ a : Ω, bk.π (s : ℂ) a = (π₀ a : ℂ) := fun a ↦ by
    simp only [BetheKernel.π, hP_eq, ← Complex.ofReal_sum, hrow a]
  have hmat : 1 - ((d : ℂ) - 1) • tensorCenteredKernel bk (s : ℂ) (s : ℂ) =
      Complex.ofRealHom.mapMatrix (1 - ((d : ℝ) - 1) •
        (realCenteredKernel π₀ P₀ ⊗ₖ realCenteredKernel π₀ P₀)) := by
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    change (1 - ((d : ℂ) - 1) • tensorCenteredKernel bk (s : ℂ) (s : ℂ)) (a₁, a₂) (b₁, b₂) =
      (((1 - ((d : ℝ) - 1) •
        (realCenteredKernel π₀ P₀ ⊗ₖ realCenteredKernel π₀ P₀)) (a₁, a₂) (b₁, b₂) : ℝ) : ℂ)
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      tensorCenteredKernel, pairedEdgeMatrix, BetheKernel.RMat, BetheKernel.KMat,
      BetheKernel.JMat, BetheKernel.K, realCenteredKernel, Matrix.kronecker_apply,
      Matrix.of_apply, hP_eq, hπC]
    split_ifs <;> push_cast <;> rfl
  rw [hmat, ← RingHom.map_det Complex.ofRealHom]; rfl

/-- Real-line positivity and limit of `cmFirstMoment` at a real parameter `s` inside `pkg.r₀`. -/
theorem rssc_real_firstMoment_limit_pos {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {bk : BetheKernel Ω} {d : ℕ} (hd : 3 ≤ d) {U₀ : Set ℂ} {t₀ : ℝ} {B : Set (Ω → Ω → ℝ)}
    (pkg : LocalMomentsPkg bk d U₀ t₀ B) {s : ℝ} (hsD₀ : (s : ℂ) ∈ Metric.ball (t₀ : ℂ) pkg.r₀)
    (hreal : RealKernelAt bk d s) :
    (∀ n (g : RegPairing d n),
      (normPartitionFnPairing bk g (s : ℂ)).im = 0 ∧
      0 ≤ (normPartitionFnPairing bk g (s : ℂ)).re) ∧
    (∀ n, (cmFirstMoment d n bk (s : ℂ)).im = 0 ∧ 0 ≤ (cmFirstMoment d n bk (s : ℂ)).re) ∧
    0 < ((pkg.sqrtDetR₁ (s : ℂ))⁻¹).re ∧
    Tendsto (fun n ↦ (cmFirstMoment d n bk (s : ℂ)).re) (admissibleFilter d)
      (𝓝 ((pkg.sqrtDetR₁ (s : ℂ))⁻¹).re) := by
  have : (admissibleFilter d).NeBot := admissibleFilter_neBot_rssc hd
  obtain ⟨π₀, P₀, hP_eq, hP_nn, hπ_pos, _, _, hrow, _, _⟩ := hreal
  have hP_rn : ∀ a b : Ω, (bk.P (s : ℂ) a b).im = 0 ∧ 0 ≤ (bk.P (s : ℂ) a b).re :=
    fun a b ↦ by
      rw [hP_eq a b, Complex.ofReal_im, Complex.ofReal_re]; exact ⟨rfl, hP_nn a b⟩
  have hπ_re : ∀ a : Ω, 0 < (bk.π (s : ℂ) a).re := fun a ↦ by
    have hπC : bk.π (s : ℂ) a = (π₀ a : ℂ) := by
      simp only [BetheKernel.π, hP_eq, ← Complex.ofReal_sum, hrow a]
    rw [hπC, Complex.ofReal_re]; exact hπ_pos a
  have hA_rn := fun n ↦ cmFirstMoment_real_nonneg_of_P_nonneg bk d n hP_rn hπ_re
  have hfirst_pt :=
    (pkg.hfirst_lim.tendsto_at hsD₀).mono_left (admissibleFilter_le_evenProdFilter d)
  have hlim_re := Complex.continuous_re.continuousAt.tendsto.comp hfirst_pt
  have him0 : ((pkg.sqrtDetR₁ (s : ℂ))⁻¹).im = 0 :=
    tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hfirst_pt)
      (tendsto_const_nhds.congr fun n ↦ (hA_rn n).1.symm)
  have hre_pos : 0 < ((pkg.sqrtDetR₁ (s : ℂ))⁻¹).re := by
    have hge := ge_of_tendsto hlim_re (Eventually.of_forall fun n ↦ (hA_rn n).2)
    rcases hge.eq_or_lt with h0 | hp
    · exact ((inv_ne_zero (pkg.hsqrtR₁_pos _ hsD₀).2) (Complex.ext h0.symm him0)).elim
    · exact hp
  exact ⟨fun _ g ↦ normPartitionFnPairing_real_nonneg_of_P_nonneg bk g hP_rn hπ_re,
    hA_rn, hre_pos, hlim_re⟩

/-- Converts Lemma 4.21's first-moment truncation bound into exponential missing-mass decay. -/
theorem rssc_missing_mass_tail_of_truncation {Ω : Type*} [Fintype Ω] {bk : BetheKernel Ω}
    {d : ℕ} {s : ℝ} {E : ∀ n, Set (RegPairing d n)} {γ M_a : ℝ} (hγ : 0 < γ) (hM_a : 0 < M_a)
    (hZ_real : ∀ n (g : RegPairing d n),
      (normPartitionFnPairing bk g (s : ℂ)).im = 0 ∧
      0 ≤ (normPartitionFnPairing bk g (s : ℂ)).re)
    (hA_im : ∀ n, (cmFirstMoment d n bk (s : ℂ)).im = 0)
    (ha_pos : ∀ᶠ n in admissibleFilter d, 0 < (cmFirstMoment d n bk (s : ℂ)).re)
    (htrunc1 : ∀ᶠ n in admissibleFilter d,
      ‖(∫ g, truncatedPartitionFn bk (E n) g (s : ℂ) ∂cmMeasure d n) -
          cmFirstMoment d n bk (s : ℂ)‖ ≤
        M_a * Real.exp (-γ * (n : ℝ)) * ‖cmFirstMoment d n bk (s : ℂ)‖) :
    ∃ C_tail ≥ (0 : ℝ), ∃ γ' > (0 : ℝ), ∀ᶠ n in admissibleFilter d,
      (open scoped Classical in
        ∫ g, (if g ∈ E n then (0 : ℝ) else (normPartitionFnPairing bk g (s : ℂ)).re)
          ∂cmMeasure d n) / (cmFirstMoment d n bk (s : ℂ)).re ≤
        C_tail * Real.exp (-γ' * (n : ℝ)) := by
  classical
  refine ⟨M_a, hM_a.le, γ, hγ, ?_⟩
  filter_upwards [htrunc1, ha_pos] with n h1 hpos
  have hdiff_eq :
      (∫ g, truncatedPartitionFn bk (E n) g (s : ℂ) ∂cmMeasure d n) -
        cmFirstMoment d n bk (s : ℂ) =
      -(((∫ g, (if g ∈ E n then (0 : ℝ) else (normPartitionFnPairing bk g (s : ℂ)).re)
        ∂cmMeasure d n : ℝ) : ℂ)) := by
    rw [cmFirstMoment, integral_cmMeasure_sub_complex, ← rssc_integral_cmMeasure_ofReal,
      ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
    dsimp only; unfold truncatedPartitionFn
    by_cases hg : g ∈ E n
    · simp [hg]
    · simp only [hg, ↓reduceIte, zero_sub, neg_inj]
      exact Complex.ext rfl (by rw [Complex.ofReal_im, (hZ_real n g).1])
  have hnorm_diff :
      ‖(∫ g, truncatedPartitionFn bk (E n) g (s : ℂ) ∂cmMeasure d n) -
        cmFirstMoment d n bk (s : ℂ)‖ =
      ∫ g, (if g ∈ E n then (0 : ℝ) else (normPartitionFnPairing bk g (s : ℂ)).re)
        ∂cmMeasure d n := by
    rw [hdiff_eq, norm_neg, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun g ↦
      by split_ifs <;> first | exact le_rfl | exact (hZ_real n g).2)]
  rw [hnorm_diff, rssc_complex_norm_eq_re (hA_im n) hpos.le] at h1
  exact (div_le_iff₀ hpos).mpr h1

/-- Extracts eventual positivity of `‖truncatedFirstMoment‖` and `(B4)` second-moment ratio upper
bounds from Lemma 4.21 truncation bounds and the local second-moment ratio limit. -/
theorem rssc_second_moment_ratio_upper_of_truncation {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {bk : BetheKernel Ω} {d : ℕ} {s : ℝ} {B : Set (Ω → Ω → ℝ)}
    {E : ∀ n, Set (RegPairing d n)} {γ M_a lim : ℝ} (hγ : 0 < γ)
    (hZ_real : ∀ n (g : RegPairing d n),
      (normPartitionFnPairing bk g (s : ℂ)).im = 0 ∧
      0 ≤ (normPartitionFnPairing bk g (s : ℂ)).re)
    (ha_pos : ∀ᶠ n in admissibleFilter d, 0 < (cmFirstMoment d n bk (s : ℂ)).re)
    (hrat_tend : Tendsto (fun n ↦
      ‖cmLocalSecondMoment d n bk B (s : ℂ) (s : ℂ) /
        (cmFirstMoment d n bk (s : ℂ) * cmFirstMoment d n bk (s : ℂ))‖)
      (admissibleFilter d) (𝓝 lim))
    (htrunc_s : ∀ᶠ n in admissibleFilter d,
      ‖(∫ g, truncatedPartitionFn bk (E n) g (s : ℂ) ∂cmMeasure d n) -
          cmFirstMoment d n bk (s : ℂ)‖ ≤
        M_a * Real.exp (-γ * (n : ℝ)) * ‖cmFirstMoment d n bk (s : ℂ)‖ ∧
      ‖(∫ g, truncatedPartitionFn bk (E n) g (s : ℂ) *
            truncatedPartitionFn bk (E n) g (s : ℂ) ∂cmMeasure d n) -
          cmLocalSecondMoment d n bk B (s : ℂ) (s : ℂ)‖ ≤
        M_a ^ 2 * Real.exp (-γ * (n : ℝ)) *
          ‖cmFirstMoment d n bk (s : ℂ) * cmFirstMoment d n bk (s : ℂ)‖) :
    (∀ᶠ n in admissibleFilter d, 0 < ‖truncatedFirstMoment bk (E n) (s : ℂ)‖) ∧
    (∀ ε > 0, ∀ᶠ n in admissibleFilter d,
      (∫ g, ‖truncatedNormZ bk (E n) g (s : ℂ)‖ ^ 2 ∂cmMeasure d n) /
        ‖truncatedFirstMoment bk (E n) (s : ℂ)‖ ^ 2 ≤ lim + ε) := by
  have hden_tend : Tendsto (fun n ↦
      ‖truncatedFirstMoment bk (E n) (s : ℂ)‖ / ‖cmFirstMoment d n bk (s : ℂ)‖)
      (admissibleFilter d) (𝓝 1) := by
    refine Metric.tendsto_nhds.mpr fun η hη ↦ ?_
    have hexp_ev := (rssc_tendsto_norm_exp_neg_mul_zero (d := d) (C := M_a) hγ).eventually
      (gt_mem_nhds hη)
    filter_upwards [htrunc_s, hexp_ev, ha_pos] with n htr hexp hpos
    have hA_pos : 0 < ‖cmFirstMoment d n bk (s : ℂ)‖ := lt_of_lt_of_le hpos (Complex.re_le_norm _)
    rw [Real.dist_eq, show ‖truncatedFirstMoment bk (E n) (s : ℂ)‖ /
        ‖cmFirstMoment d n bk (s : ℂ)‖ - 1 =
      (‖truncatedFirstMoment bk (E n) (s : ℂ)‖ - ‖cmFirstMoment d n bk (s : ℂ)‖) /
        ‖cmFirstMoment d n bk (s : ℂ)‖ by field_simp [hA_pos.ne'],
      abs_div, abs_of_pos hA_pos, div_lt_iff₀ hA_pos]
    exact (abs_norm_sub_norm_le _ _).trans_lt
      (htr.1.trans_lt (mul_lt_mul_of_pos_right hexp hA_pos))
  have hAn_pos_ev : ∀ᶠ n in admissibleFilter d, 0 < ‖truncatedFirstMoment bk (E n) (s : ℂ)‖ := by
    filter_upwards [ha_pos, hden_tend.eventually (lt_mem_nhds zero_lt_one)] with n hpos hrat
    have hA_pos : 0 < ‖cmFirstMoment d n bk (s : ℂ)‖ := lt_of_lt_of_le hpos (Complex.re_le_norm _)
    have hmul := (lt_div_iff₀ hA_pos).mp hrat
    linarith
  refine ⟨hAn_pos_ev, fun ε hε ↦ ?_⟩
  have hnum := hrat_tend.add (rssc_tendsto_norm_exp_neg_mul_zero (d := d) (C := M_a ^ 2) hγ)
  rw [add_zero] at hnum
  have hden2 := hden_tend.pow 2
  rw [one_pow] at hden2
  have htop_tend := hnum.div hden2 one_ne_zero
  rw [div_one] at htop_tend
  filter_upwards [htrunc_s, htop_tend.eventually (gt_mem_nhds (by linarith : lim < lim + ε)),
    hAn_pos_ev, ha_pos] with n htr htop hAn_pos hpos
  have han_pos : 0 < ‖cmFirstMoment d n bk (s : ℂ)‖ := lt_of_lt_of_le hpos (Complex.re_le_norm _)
  have hsq_eq : (∫ g, ‖truncatedNormZ bk (E n) g (s : ℂ)‖ ^ 2 ∂cmMeasure d n) =
      (∫ g, truncatedPartitionFn bk (E n) g (s : ℂ) *
        truncatedPartitionFn bk (E n) g (s : ℂ) ∂cmMeasure d n).re := by
    have hpt : ∀ g : RegPairing d n,
        truncatedPartitionFn bk (E n) g (s : ℂ) * truncatedPartitionFn bk (E n) g (s : ℂ) =
          ((‖truncatedNormZ bk (E n) g (s : ℂ)‖ ^ 2 : ℝ) : ℂ) := fun g ↦ by
      have him : (truncatedNormZ bk (E n) g (s : ℂ)).im = 0 ∧
          0 ≤ (truncatedNormZ bk (E n) g (s : ℂ)).re := by
        unfold truncatedNormZ; split_ifs <;> first | exact hZ_real n g | exact ⟨rfl, le_rfl⟩
      have hcast : truncatedNormZ bk (E n) g (s : ℂ) =
          ((truncatedNormZ bk (E n) g (s : ℂ)).re : ℂ) :=
        Complex.ext rfl (by rw [Complex.ofReal_im, him.1])
      change truncatedNormZ bk (E n) g (s : ℂ) * truncatedNormZ bk (E n) g (s : ℂ) = _
      rw [rssc_complex_norm_eq_re him.1 him.2]
      conv_lhs => rw [hcast]
      rw [← Complex.ofReal_mul, sq]
    rw [integral_congr_ae (ae_of_all _ hpt), rssc_integral_cmMeasure_ofReal, Complex.ofReal_re]
  have hnum_le : (∫ g, ‖truncatedNormZ bk (E n) g (s : ℂ)‖ ^ 2 ∂cmMeasure d n) ≤
      (‖cmLocalSecondMoment d n bk B (s : ℂ) (s : ℂ) /
          (cmFirstMoment d n bk (s : ℂ) * cmFirstMoment d n bk (s : ℂ))‖ +
        M_a ^ 2 * Real.exp (-γ * (n : ℝ))) * ‖cmFirstMoment d n bk (s : ℂ)‖ ^ 2 := by
    have htri := norm_add_le
      ((∫ g, truncatedPartitionFn bk (E n) g (s : ℂ) *
          truncatedPartitionFn bk (E n) g (s : ℂ) ∂cmMeasure d n) -
        cmLocalSecondMoment d n bk B (s : ℂ) (s : ℂ))
      (cmLocalSecondMoment d n bk B (s : ℂ) (s : ℂ))
    simp only [sub_add_cancel] at htri
    calc (∫ g, ‖truncatedNormZ bk (E n) g (s : ℂ)‖ ^ 2 ∂cmMeasure d n)
        ≤ ‖∫ g, truncatedPartitionFn bk (E n) g (s : ℂ) *
            truncatedPartitionFn bk (E n) g (s : ℂ) ∂cmMeasure d n‖ :=
          hsq_eq ▸ Complex.re_le_norm _
      _ ≤ ‖cmLocalSecondMoment d n bk B (s : ℂ) (s : ℂ)‖ +
            M_a ^ 2 * Real.exp (-γ * (n : ℝ)) *
              ‖cmFirstMoment d n bk (s : ℂ) * cmFirstMoment d n bk (s : ℂ)‖ := by linarith [htr.2]
      _ = (‖cmLocalSecondMoment d n bk B (s : ℂ) (s : ℂ) /
              (cmFirstMoment d n bk (s : ℂ) * cmFirstMoment d n bk (s : ℂ))‖ +
            M_a ^ 2 * Real.exp (-γ * (n : ℝ))) * ‖cmFirstMoment d n bk (s : ℂ)‖ ^ 2 := by
          rw [norm_div, norm_mul, sq]; field_simp [han_pos.ne']
  calc (∫ g, ‖truncatedNormZ bk (E n) g (s : ℂ)‖ ^ 2 ∂cmMeasure d n) /
        ‖truncatedFirstMoment bk (E n) (s : ℂ)‖ ^ 2
      ≤ ((‖cmLocalSecondMoment d n bk B (s : ℂ) (s : ℂ) /
            (cmFirstMoment d n bk (s : ℂ) * cmFirstMoment d n bk (s : ℂ))‖ +
          M_a ^ 2 * Real.exp (-γ * (n : ℝ))) * ‖cmFirstMoment d n bk (s : ℂ)‖ ^ 2) /
        ‖truncatedFirstMoment bk (E n) (s : ℂ)‖ ^ 2 :=
        div_le_div_of_nonneg_right hnum_le (sq_nonneg _)
    _ = (‖cmLocalSecondMoment d n bk B (s : ℂ) (s : ℂ) /
            (cmFirstMoment d n bk (s : ℂ) * cmFirstMoment d n bk (s : ℂ))‖ +
          M_a ^ 2 * Real.exp (-γ * (n : ℝ))) /
        (‖truncatedFirstMoment bk (E n) (s : ℂ)‖ / ‖cmFirstMoment d n bk (s : ℂ)‖) ^ 2 := by
        rw [div_pow]; field_simp [hAn_pos.ne', han_pos.ne']
    _ ≤ lim + ε := htop.le

/-- Uniform lower/upper bounds on `partialLocalSecondMomentMean` and `cmFirstMoment` over a compact
subdisk `closedBall t₀ r_sub` (`0 < r_sub < pkg.r₀`). -/
theorem rssc_localMoments_compact_bounds {d : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {bk : BetheKernel Ω} {U₀ : Set ℂ} {t₀ : ℝ} {B : Set (Ω → Ω → ℝ)}
    (pkg : LocalMomentsPkg bk d U₀ t₀ B) {r_sub : ℝ} (hr_sub : 0 < r_sub) (hr_lt : r_sub < pkg.r₀) :
    let K₀ : Set ℂ := Metric.closedBall (t₀ : ℂ) r_sub
    ∃ c_star C_star M_a : ℝ, 0 < c_star ∧ 0 < C_star ∧ 0 < M_a ∧
      ∀ᶠ n : ℕ in admissibleFilter d,
        ∀ {x : ℝ}, (x : ℂ) ∈ K₀ → SafeBetheKernel bk x →
          c_star ≤ partialLocalSecondMomentMean d n bk B x ∧
          partialLocalSecondMomentMean d n bk B x /
            (partialFirstMoment d n (d * n / 2) bk x) ^ 2 ≤ C_star ∧
          ∀ z ∈ K₀, partialFirstMoment d n (d * n / 2) bk x ≤
            M_a * ‖cmFirstMoment d n bk z‖ := by
  intro K₀
  have hK₀_sub : K₀ ⊆ Metric.ball (t₀ : ℂ) pkg.r₀ := Metric.closedBall_subset_ball hr_lt
  have hK₀_cpt : IsCompact K₀ := isCompact_closedBall _ _
  have hK₀_ne : K₀.Nonempty := ⟨(t₀ : ℂ), Metric.mem_closedBall_self hr_sub.le⟩
  have hcont₁ : ContinuousOn (fun z ↦ ‖(pkg.sqrtDetR₁ z)⁻¹‖) K₀ :=
    ((pkg.hsqrtR₁_diff.mono hK₀_sub).continuousOn.inv₀ fun z hz ↦
      (pkg.hsqrtR₁_pos z (hK₀_sub hz)).2).norm
  obtain ⟨z_min, hz_min, hmin₁⟩ := hK₀_cpt.exists_isMinOn hK₀_ne hcont₁
  obtain ⟨z_max, _, hmax₁⟩ := hK₀_cpt.exists_isMaxOn hK₀_ne hcont₁
  let m₁ : ℝ := ‖(pkg.sqrtDetR₁ z_min)⁻¹‖
  let M₁ : ℝ := ‖(pkg.sqrtDetR₁ z_max)⁻¹‖
  have hm₁ : 0 < m₁ := norm_pos_iff.mpr (inv_ne_zero (pkg.hsqrtR₁_pos z_min (hK₀_sub hz_min)).2)
  have hM₁ : 0 < M₁ := hm₁.trans_le (hmax₁ hz_min)
  have hK₂_sub : K₀ ×ˢ K₀ ⊆ Metric.ball (t₀ : ℂ) pkg.r₀ ×ˢ Metric.ball (t₀ : ℂ) pkg.r₀ :=
    Set.prod_mono hK₀_sub hK₀_sub
  have hcontT : ContinuousOn (fun p ↦ ‖(pkg.sqrtDetTensor p)⁻¹‖) (K₀ ×ˢ K₀) :=
    ((pkg.hsqrtT_diff.mono hK₂_sub).continuousOn.inv₀ fun p hp ↦
      (pkg.hsqrtT_pos p (hK₂_sub hp)).2).norm
  obtain ⟨p_min, hp_min, hminT⟩ := (hK₀_cpt.prod hK₀_cpt).exists_isMinOn (hK₀_ne.prod hK₀_ne) hcontT
  obtain ⟨p_max, _, hmaxT⟩ := (hK₀_cpt.prod hK₀_cpt).exists_isMaxOn (hK₀_ne.prod hK₀_ne) hcontT
  let mT : ℝ := ‖(pkg.sqrtDetTensor p_min)⁻¹‖
  let MT : ℝ := ‖(pkg.sqrtDetTensor p_max)⁻¹‖
  have hmT : 0 < mT := norm_pos_iff.mpr (inv_ne_zero (pkg.hsqrtT_pos p_min (hK₂_sub hp_min)).2)
  have hMT : 0 < MT := hmT.trans_le (hmaxT hp_min)
  refine ⟨(mT / 2) * (m₁ / 2) ^ 2, MT + 1, (M₁ + 1) / (m₁ / 2),
    by positivity, by positivity, by positivity, ?_⟩
  have hlim₁ := Metric.tendstoUniformlyOn_iff.mp
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball).mp pkg.hfirst_lim
      K₀ hK₀_sub hK₀_cpt) (min (m₁ / 2) 1) (lt_min (half_pos hm₁) zero_lt_one)
  have hlimT := Metric.tendstoUniformlyOn_iff.mp
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact
      (Metric.isOpen_ball.prod Metric.isOpen_ball)).mp pkg.hratio_lim
      (K₀ ×ˢ K₀) hK₂_sub (hK₀_cpt.prod hK₀_cpt))
    (min (mT / 2) 1) (lt_min (half_pos hmT) zero_lt_one)
  have hadm_ev : ∀ᶠ n : ℕ in admissibleFilter d, AdmissibleN d n :=
    Filter.mem_inf_of_right (Filter.mem_principal_self _)
  filter_upwards [hlim₁.filter_mono (admissibleFilter_le_evenProdFilter d),
    hlimT.filter_mono (admissibleFilter_le_evenProdFilter d), hadm_ev] with n hn₁ hnT hadm
  intro x hxK hk
  have heven : Even (d * n) := hadm.2.2
  have hP_rn : ∀ a b : Ω, (bk.P (x : ℂ) a b).im = 0 ∧ 0 ≤ (bk.P (x : ℂ) a b).re := fun a b ↦
    ⟨hk.P_real a b, by
      rw [hk.P_eq a b]; exact mul_nonneg (mul_nonneg (hk.π_nonneg a) (hk.π_nonneg b))
        (hk.M_nonneg a b)⟩
  have h1_bds : ∀ z ∈ K₀, m₁ / 2 ≤ ‖cmFirstMoment d n bk z‖ ∧ ‖cmFirstMoment d n bk z‖ ≤ M₁ + 1 :=
    fun z hz ↦ by
      have hd := hn₁ z hz; rw [Complex.dist_eq] at hd
      have hge : m₁ ≤ ‖(pkg.sqrtDetR₁ z)⁻¹‖ := hmin₁ hz
      have hle : ‖(pkg.sqrtDetR₁ z)⁻¹‖ ≤ M₁ := hmax₁ hz
      have hlo := norm_sub_norm_le (pkg.sqrtDetR₁ z)⁻¹
        ((pkg.sqrtDetR₁ z)⁻¹ - cmFirstMoment d n bk z)
      have hhi := norm_sub_le (pkg.sqrtDetR₁ z)⁻¹ ((pkg.sqrtDetR₁ z)⁻¹ - cmFirstMoment d n bk z)
      simp only [sub_sub_cancel] at hlo hhi
      exact ⟨by linarith [min_le_left (m₁ / 2) 1], by linarith [min_le_right (m₁ / 2) 1]⟩
  have ha_eq := partialFirstMoment_max_eq_cmFirstMoment_re heven bk hk.P_real
  have ha_rn := cmFirstMoment_real_nonneg_of_P_nonneg bk d n hP_rn hk.π_pos
  have ha_norm : ‖cmFirstMoment d n bk (x : ℂ)‖ = partialFirstMoment d n (d * n / 2) bk x :=
    (rssc_complex_norm_eq_re ha_rn.1 ha_rn.2).trans ha_eq.symm
  have hS_eq := partialLocalSecondMomentMean_eq_re heven hk B
  have hS_rn := cmLocalSecondMoment_real_nonneg_of_P_nonneg bk d n B hP_rn hk.π_pos
  have hS_norm : ‖cmLocalSecondMoment d n bk B (x : ℂ) (x : ℂ)‖ =
      partialLocalSecondMomentMean d n bk B x :=
    (rssc_complex_norm_eq_re hS_rn.1 hS_rn.2).trans hS_eq.symm
  have hrat_norm :
      ‖cmLocalSecondMoment d n bk B (x : ℂ) (x : ℂ) /
          (cmFirstMoment d n bk (x : ℂ) * cmFirstMoment d n bk (x : ℂ))‖ =
      partialLocalSecondMomentMean d n bk B x / (partialFirstMoment d n (d * n / 2) bk x) ^ 2 := by
    rw [norm_div, norm_mul, hS_norm, ha_norm, sq]
  have hdT := hnT ((x : ℂ), (x : ℂ)) ⟨hxK, hxK⟩; rw [Complex.dist_eq] at hdT
  have hT_ge : mT ≤ ‖(pkg.sqrtDetTensor ((x : ℂ), (x : ℂ)))⁻¹‖ := hminT ⟨hxK, hxK⟩
  have hT_le : ‖(pkg.sqrtDetTensor ((x : ℂ), (x : ℂ)))⁻¹‖ ≤ MT := hmaxT ⟨hxK, hxK⟩
  have hloT := norm_sub_norm_le (pkg.sqrtDetTensor ((x : ℂ), (x : ℂ)))⁻¹
    ((pkg.sqrtDetTensor ((x : ℂ), (x : ℂ)))⁻¹ - cmLocalSecondMoment d n bk B (x : ℂ) (x : ℂ) /
      (cmFirstMoment d n bk (x : ℂ) * cmFirstMoment d n bk (x : ℂ)))
  have hhiT := norm_sub_le (pkg.sqrtDetTensor ((x : ℂ), (x : ℂ)))⁻¹
    ((pkg.sqrtDetTensor ((x : ℂ), (x : ℂ)))⁻¹ - cmLocalSecondMoment d n bk B (x : ℂ) (x : ℂ) /
      (cmFirstMoment d n bk (x : ℂ) * cmFirstMoment d n bk (x : ℂ)))
  simp only [sub_sub_cancel] at hloT hhiT
  have hrat_lo : mT / 2 ≤
      partialLocalSecondMomentMean d n bk B x / (partialFirstMoment d n (d * n / 2) bk x) ^ 2 := by
    rw [← hrat_norm]; linarith [min_le_left (mT / 2) 1]
  have hrat_hi :
      partialLocalSecondMomentMean d n bk B x / (partialFirstMoment d n (d * n / 2) bk x) ^ 2 ≤
        MT + 1 := by
    rw [← hrat_norm]; linarith [min_le_right (mT / 2) 1]
  have ha_lo : m₁ / 2 ≤ partialFirstMoment d n (d * n / 2) bk x := ha_norm ▸ (h1_bds (x : ℂ) hxK).1
  have ha_hi : partialFirstMoment d n (d * n / 2) bk x ≤ M₁ + 1 := ha_norm ▸ (h1_bds (x : ℂ) hxK).2
  have ha_pos : 0 < partialFirstMoment d n (d * n / 2) bk x := (half_pos hm₁).trans_le ha_lo
  refine ⟨?_, hrat_hi, fun z hz ↦ ?_⟩
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha_lo 2)
      (by positivity)).trans ((le_div_iff₀ (sq_pos_of_pos ha_pos)).mp hrat_lo)
  · have h1 : partialFirstMoment d n (d * n / 2) bk x ≤ ((M₁ + 1) / (m₁ / 2)) * (m₁ / 2) := by
      rw [div_mul_cancel₀ _ (half_pos hm₁).ne']; exact ha_hi
    exact h1.trans (mul_le_mul_of_nonneg_left (h1_bds z hz).1 (by positivity))

private lemma truncatedFirstMoment_tendsto_of_truncation {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {bk : BetheKernel Ω} {d : ℕ} {U₀ : Set ℂ} {t₀ r₁ t_c r_c γ M_a : ℝ}
    {B : Set (Ω → Ω → ℝ)} {E : ∀ n, Set (RegPairing d n)} (pkg : LocalMomentsPkg bk d U₀ t₀ B)
    (hr₁_lt : r₁ < pkg.r₀) (hball_sub : Metric.ball (t_c : ℂ) r_c ⊆ Metric.ball (t₀ : ℂ) r₁)
    (hγ : 0 < γ) (hM_a : 0 < M_a) (htrunc : HasTruncBounds bk d B E t₀ r₁ γ M_a)
    (K : Set ℂ) (hK : K ⊆ Metric.ball (t_c : ℂ) r_c) (hK_cpt : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in admissibleFilter d, ∀ z ∈ K,
      ‖truncatedFirstMoment bk (E n) z - (pkg.sqrtDetR₁ z)⁻¹‖ < ε := by
  by_cases hK_ne : K.Nonempty
  · have hK_D₁ : K ⊆ Metric.ball (t₀ : ℂ) r₁ := hK.trans hball_sub
    have hK_r₀ : K ⊆ Metric.ball (t₀ : ℂ) pkg.r₀ := hK_D₁.trans (Metric.ball_subset_ball hr₁_lt.le)
    have hcont : ContinuousOn (fun z ↦ ‖(pkg.sqrtDetR₁ z)⁻¹‖) K :=
      ((pkg.hsqrtR₁_diff.mono hK_r₀).continuousOn.inv₀ fun z hz ↦
        (pkg.hsqrtR₁_pos z (hK_r₀ hz)).2).norm
    obtain ⟨z_max, _, hmax⟩ := hK_cpt.exists_isMaxOn hK_ne hcont
    let M_K : ℝ := ‖(pkg.sqrtDetR₁ z_max)⁻¹‖ + 1
    have hlimK := Metric.tendstoUniformlyOn_iff.mp
      ((tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball).mp pkg.hfirst_lim
        K hK_r₀ hK_cpt) (min (ε / 2) 1) (lt_min (half_pos hε) zero_lt_one)
    have hexp_ev := (rssc_tendsto_norm_exp_neg_mul_zero (d := d) (C := M_a * M_K) hγ).eventually
      (gt_mem_nhds (half_pos hε))
    filter_upwards [hlimK.filter_mono (admissibleFilter_le_evenProdFilter d), htrunc,
      hexp_ev] with n hnK htr hexp z hz
    have hd := hnK z hz; rw [Complex.dist_eq, norm_sub_rev] at hd
    have hle_max : ‖(pkg.sqrtDetR₁ z)⁻¹‖ ≤ ‖(pkg.sqrtDetR₁ z_max)⁻¹‖ := hmax hz
    have htri₁ := norm_add_le (cmFirstMoment d n bk z - (pkg.sqrtDetR₁ z)⁻¹) (pkg.sqrtDetR₁ z)⁻¹
    simp only [sub_add_cancel] at htri₁
    have ha_le : ‖cmFirstMoment d n bk z‖ ≤ M_K := by
      dsimp only [M_K]; linarith [min_le_right (ε / 2) 1]
    have htr_lt : ‖truncatedFirstMoment bk (E n) z - cmFirstMoment d n bk z‖ < ε / 2 := by
      calc ‖truncatedFirstMoment bk (E n) z - cmFirstMoment d n bk z‖
          ≤ M_a * Real.exp (-γ * (n : ℝ)) * ‖cmFirstMoment d n bk z‖ :=
            (htr z (hK_D₁ hz) z (hK_D₁ hz)).1
        _ ≤ M_a * Real.exp (-γ * (n : ℝ)) * M_K := mul_le_mul_of_nonneg_left ha_le (by positivity)
        _ = M_a * M_K * Real.exp (-γ * (n : ℝ)) := by ring
        _ < ε / 2 := hexp
    have htri₂ := norm_sub_le_norm_sub_add_norm_sub
      (truncatedFirstMoment bk (E n) z) (cmFirstMoment d n bk z) (pkg.sqrtDetR₁ z)⁻¹
    linarith [min_le_left (ε / 2) 1]
  · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
    exact Eventually.of_forall fun _ z hz ↦ (hK_ne ▸ hz).elim

private lemma truncatedRSSC_B5_of_truncation {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {bk : BetheKernel Ω} {d : ℕ} {U₀ : Set ℂ} {t₀ r₁ t_c r_c γ M_a : ℝ}
    {B : Set (Ω → Ω → ℝ)} {E : ∀ n, Set (RegPairing d n)} (pkg : LocalMomentsPkg bk d U₀ t₀ B)
    (hr₁_lt : r₁ < pkg.r₀) (hball_sub : Metric.ball (t_c : ℂ) r_c ⊆ Metric.ball (t₀ : ℂ) r₁)
    (hP_star : ∀ z : ℂ, ∀ a b : Ω, bk.P (star z) a b = star (bk.P z a b))
    (hγ : 0 < γ) (htrunc : HasTruncBounds bk d B E t₀ r₁ γ M_a)
    (K : Set ℂ) (hK_sub : K ⊆ Metric.ball (t_c : ℂ) r_c) (hK_cpt : IsCompact K) :
    ∃ C : ℝ, ∀ᶠ n in admissibleFilter d, ∀ z ∈ K,
      ∫ g, ‖truncatedNormZ bk (E n) g z‖ ^ 2 ∂cmMeasure d n ≤
        C * ‖truncatedFirstMoment bk (E n) z‖ ^ 2 := by
  by_cases hK_ne : K.Nonempty
  · let K' : Set ℂ := K ∪ (star '' K)
    have hstar_sub : star '' K ⊆ Metric.ball (t_c : ℂ) r_c := by
      rintro _ ⟨z, hz, rfl⟩
      have h1 := hK_sub hz; rw [Metric.mem_ball, Complex.dist_eq] at h1 ⊢
      have hstar_eq : star z - (t_c : ℂ) = star (z - (t_c : ℂ)) := by simp
      rw [hstar_eq, norm_star]; exact h1
    have hK'_D₁ : K' ⊆ Metric.ball (t₀ : ℂ) r₁ :=
      Set.union_subset (hK_sub.trans hball_sub) (hstar_sub.trans hball_sub)
    have hK'_r₀ : K' ⊆ Metric.ball (t₀ : ℂ) pkg.r₀ :=
      hK'_D₁.trans (Metric.ball_subset_ball hr₁_lt.le)
    have hK'_cpt : IsCompact K' := hK_cpt.union (hK_cpt.image continuous_star)
    have hK'_ne : K'.Nonempty := hK_ne.mono Set.subset_union_left
    have hcontT : ContinuousOn (fun p ↦ ‖(pkg.sqrtDetTensor p)⁻¹‖) (K' ×ˢ K') :=
      ((pkg.hsqrtT_diff.mono (Set.prod_mono hK'_r₀ hK'_r₀)).continuousOn.inv₀ fun p hp ↦
        (pkg.hsqrtT_pos p ⟨hK'_r₀ hp.1, hK'_r₀ hp.2⟩).2).norm
    obtain ⟨p_max, _, hmaxT⟩ := (hK'_cpt.prod hK'_cpt).exists_isMaxOn (hK'_ne.prod hK'_ne) hcontT
    let MT : ℝ := ‖(pkg.sqrtDetTensor p_max)⁻¹‖
    have hlimT := Metric.tendstoUniformlyOn_iff.mp
      ((tendstoLocallyUniformlyOn_iff_forall_isCompact
        (Metric.isOpen_ball.prod Metric.isOpen_ball)).mp pkg.hratio_lim
        (K' ×ˢ K') (Set.prod_mono hK'_r₀ hK'_r₀) (hK'_cpt.prod hK'_cpt)) 1 zero_lt_one
    have hneK' := (pkg.hfirst_ne K' hK'_r₀ hK'_cpt).filter_mono
      (admissibleFilter_le_evenProdFilter d)
    have hexp1 := (rssc_tendsto_norm_exp_neg_mul_zero (d := d) (C := M_a) hγ).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    have hexp2 := (rssc_tendsto_norm_exp_neg_mul_zero (d := d) (C := M_a ^ 2) hγ).eventually
      (gt_mem_nhds zero_lt_one)
    refine ⟨4 * (MT + 2), ?_⟩
    filter_upwards [hlimT.filter_mono (admissibleFilter_le_evenProdFilter d), hneK', htrunc,
      hexp1, hexp2] with n hnT hne htr he1 he2 z hz
    have hzK' : z ∈ K' := Or.inl hz
    have hszK' : star z ∈ K' := Or.inr ⟨z, hz, rfl⟩
    have hsq_eq : (∫ g, ‖truncatedNormZ bk (E n) g z‖ ^ 2 ∂cmMeasure d n) =
        (∫ g, truncatedPartitionFn bk (E n) g z *
          truncatedPartitionFn bk (E n) g (star z) ∂cmMeasure d n).re := by
      have hpt : ∀ g : RegPairing d n,
          truncatedPartitionFn bk (E n) g z * truncatedPartitionFn bk (E n) g (star z) =
            ((‖truncatedNormZ bk (E n) g z‖ ^ 2 : ℝ) : ℂ) := fun g ↦ by
        change truncatedNormZ bk (E n) g z * truncatedNormZ bk (E n) g (star z) = _
        rw [truncatedNormZ_star bk hP_star, Complex.star_def, Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
      rw [integral_congr_ae (ae_of_all _ hpt), rssc_integral_cmMeasure_ofReal, Complex.ofReal_re]
    have ha_star : ‖cmFirstMoment d n bk z * cmFirstMoment d n bk (star z)‖ =
        ‖cmFirstMoment d n bk z‖ ^ 2 := by
      rw [cmFirstMoment_star bk hP_star, norm_mul, norm_star, sq]
    have hAn_ge : (1 / 2 : ℝ) * ‖cmFirstMoment d n bk z‖ ≤ ‖truncatedFirstMoment bk (E n) z‖ := by
      have h1 : ‖truncatedFirstMoment bk (E n) z - cmFirstMoment d n bk z‖ ≤
          M_a * Real.exp (-γ * (n : ℝ)) * ‖cmFirstMoment d n bk z‖ :=
        (htr z (hK'_D₁ hzK') z (hK'_D₁ hzK')).1
      have htri : ‖cmFirstMoment d n bk z‖ -
          ‖truncatedFirstMoment bk (E n) z - cmFirstMoment d n bk z‖ ≤
          ‖truncatedFirstMoment bk (E n) z‖ := by
        rw [norm_sub_rev]
        simpa only [sub_sub_cancel] using norm_sub_norm_le (cmFirstMoment d n bk z)
          (cmFirstMoment d n bk z - truncatedFirstMoment bk (E n) z)
      have hbd := mul_le_mul_of_nonneg_right he1.le (norm_nonneg (cmFirstMoment d n bk z))
      linarith
    have han_sq_le : ‖cmFirstMoment d n bk z‖ ^ 2 ≤ 4 * ‖truncatedFirstMoment bk (E n) z‖ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hAn_ge 2; linarith
    have hT_le : ‖cmLocalSecondMoment d n bk B z (star z)‖ ≤
        (MT + 1) * ‖cmFirstMoment d n bk z‖ ^ 2 := by
      have hdT := hnT (z, star z) ⟨hzK', hszK'⟩; rw [Complex.dist_eq] at hdT
      have hhi := norm_sub_le (pkg.sqrtDetTensor (z, star z))⁻¹
        ((pkg.sqrtDetTensor (z, star z))⁻¹ - cmLocalSecondMoment d n bk B z (star z) /
          (cmFirstMoment d n bk z * cmFirstMoment d n bk (star z)))
      simp only [sub_sub_cancel] at hhi
      have hmax' : ‖(pkg.sqrtDetTensor (z, star z))⁻¹‖ ≤ MT := hmaxT ⟨hzK', hszK'⟩
      have hrat_le : ‖cmLocalSecondMoment d n bk B z (star z) /
          (cmFirstMoment d n bk z * cmFirstMoment d n bk (star z))‖ ≤ MT + 1 := by linarith
      rw [norm_div, ha_star, div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr (hne z hzK')))] at hrat_le
      exact hrat_le
    have htri := norm_add_le
      ((∫ g, truncatedPartitionFn bk (E n) g z *
          truncatedPartitionFn bk (E n) g (star z) ∂cmMeasure d n) -
        cmLocalSecondMoment d n bk B z (star z))
      (cmLocalSecondMoment d n bk B z (star z))
    simp only [sub_add_cancel] at htri
    have h2 := (htr z (hK'_D₁ hzK') (star z) (hK'_D₁ hszK')).2.1
    have he2' := mul_le_mul_of_nonneg_right he2.le (sq_nonneg ‖cmFirstMoment d n bk z‖)
    calc (∫ g, ‖truncatedNormZ bk (E n) g z‖ ^ 2 ∂cmMeasure d n)
        ≤ ‖∫ g, truncatedPartitionFn bk (E n) g z *
            truncatedPartitionFn bk (E n) g (star z) ∂cmMeasure d n‖ :=
          hsq_eq ▸ Complex.re_le_norm _
      _ ≤ (MT + 2) * ‖cmFirstMoment d n bk z‖ ^ 2 := by rw [ha_star] at h2; linarith
      _ ≤ (MT + 2) * (4 * ‖truncatedFirstMoment bk (E n) z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left han_sq_le (by positivity)
      _ = 4 * (MT + 2) * ‖truncatedFirstMoment bk (E n) z‖ ^ 2 := by ring
  · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
    exact ⟨0, Eventually.of_forall fun _ z hz ↦ (hK_ne ▸ hz).elim⟩

private lemma truncatedRSSC_B2_of_truncation {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {bk : BetheKernel Ω} {d : ℕ} (hd : 3 ≤ d) {U₀ : Set ℂ} {t₀ r₁ γ M_a : ℝ}
    {B : Set (Ω → Ω → ℝ)} {E : ∀ n, Set (RegPairing d n)} (pkg : LocalMomentsPkg bk d U₀ t₀ B)
    (hr₁_lt : r₁ < pkg.r₀) (hγ : 0 < γ) (hM_a : 0 < M_a)
    (htrunc : HasTruncBounds bk d B E t₀ r₁ γ M_a)
    {s : ℝ} (hsD₁ : (s : ℂ) ∈ Metric.ball (t₀ : ℂ) r₁) (hreal : RealKernelAt bk d s)
    {m : ℕ} (j : Fin m → ℕ) :
    Tendsto (fun n ↦
      (∫ g, truncatedNormZ bk (E n) g (s : ℂ) *
          (∏ i : Fin m, ((shortCycleCount d n (i.1 + 1) g).descFactorial (j i) : ℝ) : ℂ)
          ∂cmMeasure d n) /
        truncatedFirstMoment bk (E n) (s : ℂ))
      (admissibleFilter d)
      (𝓝 (∏ i : Fin m,
        ((cyclePoissonMean d (i.1 + 1) : ℂ) *
          (1 + cycleFactorDelta bk (i.1 + 1) (s : ℂ))) ^ j i)) := by
  have hsD₀ : (s : ℂ) ∈ Metric.ball (t₀ : ℂ) pkg.r₀ := Metric.ball_subset_ball hr₁_lt.le hsD₁
  obtain ⟨hZ_real, hA_rn, hre_pos, hlim_re⟩ := rssc_real_firstMoment_limit_pos hd pkg hsD₀ hreal
  obtain ⟨π₀, P₀, hP_eq, hP_nn, hπ_pos, hπ_sum, hP_symm, hrow, hnonpos, _⟩ := hreal
  have ha_lb : ∃ c_a > (0 : ℝ), ∀ᶠ n in admissibleFilter d,
      c_a ≤ (cmFirstMoment d n bk (s : ℂ)).re :=
    ⟨((pkg.sqrtDetR₁ (s : ℂ))⁻¹).re / 2, half_pos hre_pos,
      (hlim_re.eventually (lt_mem_nhds (half_lt_self hre_pos))).mono fun _ h ↦ h.le⟩
  have ha_pos := hlim_re.eventually (lt_mem_nhds hre_pos)
  have htail := rssc_missing_mass_tail_of_truncation hγ hM_a hZ_real (fun n ↦ (hA_rn n).1) ha_pos
    (htrunc.mono fun _ hn ↦ (hn (s : ℂ) hsD₁ (s : ℂ) hsD₁).1)
  exact truncated_short_cycle_factorial_moments_complex hZ_real ha_pos E htail
    (fun i ↦ cycleFactorDelta_im_eq_zero_of_real hP_eq hrow (i.1 + 1))
    (weighted_short_cycle_factorial_moments_equiv hd hP_eq hP_nn hπ_pos hπ_sum hP_symm hrow
      hnonpos ha_lb j)

private lemma truncatedRSSC_B4_of_truncation {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {bk : BetheKernel Ω} {d : ℕ} (hd : 3 ≤ d) {U₀ : Set ℂ} {t₀ r₁ γ M_a : ℝ}
    {B : Set (Ω → Ω → ℝ)} {E : ∀ n, Set (RegPairing d n)} (pkg : LocalMomentsPkg bk d U₀ t₀ B)
    (hr₁_lt : r₁ < pkg.r₀) (hγ : 0 < γ) (htrunc : HasTruncBounds bk d B E t₀ r₁ γ M_a)
    {s : ℝ} (hsD₁ : (s : ℂ) ∈ Metric.ball (t₀ : ℂ) r₁) (hreal : RealKernelAt bk d s) :
    ∀ ε > 0, ∀ᶠ n in admissibleFilter d,
      (∫ g, ‖truncatedNormZ bk (E n) g (s : ℂ)‖ ^ 2 ∂cmMeasure d n) /
        ‖truncatedFirstMoment bk (E n) (s : ℂ)‖ ^ 2 ≤
      Real.exp (∑' k : ℕ,
        cyclePoissonMean d (k + 1) * ‖cycleFactorDelta bk (k + 1) (s : ℂ)‖ ^ 2) + ε := by
  have hsD₀ : (s : ℂ) ∈ Metric.ball (t₀ : ℂ) pkg.r₀ := Metric.ball_subset_ball hr₁_lt.le hsD₁
  obtain ⟨hZ_real, _, hre_pos, hlim_re⟩ := rssc_real_firstMoment_limit_pos hd pkg hsD₀ hreal
  obtain ⟨π₀, P₀, hP_eq, _, hπ_pos, hπ_sum, hP_symm, hrow, _, hKS_s⟩ := hreal
  have hdet := rssc_det_one_sub_tensorCenteredKernel_eq_ofReal (d := d) hP_eq hrow
  have hsq := pkg.hsqrtT_sq ((s : ℂ), (s : ℂ)) ⟨hsD₀, hsD₀⟩
  have hsqrt_eq := (eq_ofReal_sqrt_of_sq_eq_of_re_pos
    (pkg.hsqrtT_pos ((s : ℂ), (s : ℂ)) ⟨hsD₀, hsD₀⟩).1 (hsq.trans hdet)).2
  have hlim_val : ‖(pkg.sqrtDetTensor ((s : ℂ), (s : ℂ)))⁻¹‖ =
      Real.exp (∑' k : ℕ,
        cyclePoissonMean d (k + 1) * ‖cycleFactorDelta bk (k + 1) (s : ℂ)‖ ^ 2) := by
    rw [hsqrt_eq, ← Complex.ofReal_inv, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      inv_sqrt_det_one_sub_kronecker_eq_exp_tsum_norm_sq (Nat.le_of_succ_le hd) hP_eq hπ_pos
        hπ_sum hP_symm hrow hKS_s]
  have hmem : ((s : ℂ), (s : ℂ)) ∈ Metric.ball (t₀ : ℂ) pkg.r₀ ×ˢ Metric.ball (t₀ : ℂ) pkg.r₀ :=
    ⟨hsD₀, hsD₀⟩
  have hrat_tend : Tendsto (fun n ↦
      ‖cmLocalSecondMoment d n bk B (s : ℂ) (s : ℂ) /
        (cmFirstMoment d n bk (s : ℂ) * cmFirstMoment d n bk (s : ℂ))‖)
      (admissibleFilter d)
      (𝓝 (Real.exp (∑' k : ℕ,
        cyclePoissonMean d (k + 1) * ‖cycleFactorDelta bk (k + 1) (s : ℂ)‖ ^ 2))) := by
    rw [← hlim_val]
    exact ((pkg.hratio_lim.tendsto_at hmem).mono_left (admissibleFilter_le_evenProdFilter d)).norm
  exact (rssc_second_moment_ratio_upper_of_truncation hγ hZ_real
    (hlim_re.eventually (lt_mem_nhds hre_pos)) hrat_tend
    (htrunc.mono fun _ hn ↦ ⟨(hn (s : ℂ) hsD₁ (s : ℂ) hsD₁).1,
      (hn (s : ℂ) hsD₁ (s : ℂ) hsD₁).2.1⟩)).2

/-- Pure-struct builder producing `TruncatedRSSCData bk d t_c` with radius `r₁ = r_c`. -/
noncomputable def rsscBuildTruncatedRSSCDataOfTruncation {Ω : Type*}
    [Fintype Ω] [DecidableEq Ω] {bk : BetheKernel Ω} {d : ℕ} (hd : 3 ≤ d)
    {U₀ : Set ℂ} {t₀ r₁ t_c r_c γ M_a : ℝ} {B : Set (Ω → Ω → ℝ)}
    {E : ∀ n, Set (RegPairing d n)} (pkg : LocalMomentsPkg bk d U₀ t₀ B)
    (hr₁_lt : r₁ < pkg.r₀) (hr_c : 0 < r_c)
    (hball_sub : Metric.ball (t_c : ℂ) r_c ⊆ Metric.ball (t₀ : ℂ) r₁)
    {I : Set ℝ} (hI_open : IsOpen I) (ht_c_mem : t_c ∈ I)
    (hI_sub : ∀ s ∈ I, (s : ℂ) ∈ Metric.ball (t_c : ℂ) r_c)
    (hP_star : ∀ z : ℂ, ∀ a b : Ω, bk.P (star z) a b = star (bk.P z a b))
    (hP_diff : ∀ a b : Ω, DifferentiableOn ℂ (fun z ↦ bk.P z a b) (Metric.ball (t₀ : ℂ) r₁))
    (hπ_ne : ∀ z ∈ Metric.ball (t₀ : ℂ) r₁, ∀ a : Ω, bk.π z a ≠ 0)
    (hB3 : ∀ K ⊆ Metric.ball (t₀ : ℂ) r₁, IsCompact K →
      Summable (fun ℓ ↦ cyclePoissonMean d ℓ * compactSupNorm K (cycleFactorDelta bk ℓ) ^ 2))
    (hdelta_ne : ∀ ℓ ≥ 3, ∀ z ∈ Metric.ball (t₀ : ℂ) r₁, 1 + cycleFactorDelta bk ℓ z ≠ 0)
    (hreal_I : ∀ s ∈ I, RealKernelAt bk d s)
    (hγ : 0 < γ) (hM_a : 0 < M_a) (htrunc : HasTruncBounds bk d B E t₀ r₁ γ M_a) :
    TruncatedRSSCData bk d t_c :=
  { r₁ := r_c
    hr₁ := hr_c
    I := I
    hI_open := hI_open
    ht_mem := ht_c_mem
    hI_sub := hI_sub
    hP_diff := fun a b ↦ (hP_diff a b).mono hball_sub
    hπ_ne := fun z hz ↦ hπ_ne z (hball_sub hz)
    hZ_real := fun s hs ↦ (rssc_real_firstMoment_limit_pos hd pkg
      (Metric.ball_subset_ball hr₁_lt.le (hball_sub (hI_sub s hs))) (hreal_I s hs)).1
    E := E
    a := fun z ↦ (pkg.sqrtDetR₁ z)⁻¹
    ha_diff := (pkg.hsqrtR₁_diff.mono (hball_sub.trans (Metric.ball_subset_ball hr₁_lt.le))).inv
      fun z hz ↦ (pkg.hsqrtR₁_pos z (Metric.ball_subset_ball hr₁_lt.le (hball_sub hz))).2
    ha_ne := fun z hz ↦
      inv_ne_zero (pkg.hsqrtR₁_pos z (Metric.ball_subset_ball hr₁_lt.le (hball_sub hz))).2
    hA_tendsto := fun K hK hK_cpt _ hε ↦
      truncatedFirstMoment_tendsto_of_truncation pkg hr₁_lt hball_sub hγ hM_a htrunc K hK hK_cpt hε
    hB2 := fun s hs _ j ↦
      truncatedRSSC_B2_of_truncation hd pkg hr₁_lt hγ hM_a htrunc (hball_sub (hI_sub s hs))
        (hreal_I s hs) j
    hB3 := fun K hK ↦ hB3 K (hK.trans hball_sub)
    hB4 := fun s hs ↦
      truncatedRSSC_B4_of_truncation hd pkg hr₁_lt hγ htrunc (hball_sub (hI_sub s hs))
        (hreal_I s hs)
    hB5 := fun K hK_sub hK_cpt ↦
      truncatedRSSC_B5_of_truncation pkg hr₁_lt hball_sub hP_star hγ htrunc K hK_sub hK_cpt
    hdelta_ne := fun ℓ hℓ z hz ↦ hdelta_ne ℓ hℓ z (hball_sub hz) }

/-- The disk radius field `r₁` of `rsscBuildTruncatedRSSCDataOfTruncation` equals `r_c`. -/
theorem rssc_build_truncatedRSSCData_r₁ {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {bk : BetheKernel Ω} {d : ℕ} (hd : 3 ≤ d)
    {U₀ : Set ℂ} {t₀ r₁ t_c r_c γ M_a : ℝ} {B : Set (Ω → Ω → ℝ)}
    {E : ∀ n, Set (RegPairing d n)} (pkg : LocalMomentsPkg bk d U₀ t₀ B)
    (hr₁_lt : r₁ < pkg.r₀) (hr_c : 0 < r_c)
    (hball_sub : Metric.ball (t_c : ℂ) r_c ⊆ Metric.ball (t₀ : ℂ) r₁)
    {I : Set ℝ} (hI_open : IsOpen I) (ht_c_mem : t_c ∈ I)
    (hI_sub : ∀ s ∈ I, (s : ℂ) ∈ Metric.ball (t_c : ℂ) r_c)
    (hP_star : ∀ z : ℂ, ∀ a b : Ω, bk.P (star z) a b = star (bk.P z a b))
    (hP_diff : ∀ a b : Ω, DifferentiableOn ℂ (fun z ↦ bk.P z a b) (Metric.ball (t₀ : ℂ) r₁))
    (hπ_ne : ∀ z ∈ Metric.ball (t₀ : ℂ) r₁, ∀ a : Ω, bk.π z a ≠ 0)
    (hB3 : ∀ K ⊆ Metric.ball (t₀ : ℂ) r₁, IsCompact K →
      Summable (fun ℓ ↦ cyclePoissonMean d ℓ * compactSupNorm K (cycleFactorDelta bk ℓ) ^ 2))
    (hdelta_ne : ∀ ℓ ≥ 3, ∀ z ∈ Metric.ball (t₀ : ℂ) r₁, 1 + cycleFactorDelta bk ℓ z ≠ 0)
    (hreal_I : ∀ s ∈ I, RealKernelAt bk d s)
    (hγ : 0 < γ) (hM_a : 0 < M_a) (htrunc : HasTruncBounds bk d B E t₀ r₁ γ M_a) :
    (rsscBuildTruncatedRSSCDataOfTruncation hd pkg hr₁_lt hr_c hball_sub hI_open ht_c_mem
      hI_sub hP_star hP_diff hπ_ne hB3 hdelta_ne hreal_I hγ hM_a htrunc).r₁ = r_c := by
  unfold rsscBuildTruncatedRSSCDataOfTruncation; rfl

/-- Positive-parameter holomorphic truncation assembly (Lemma 4.21). -/
private lemma holomorphic_truncation_of_local_and_overlap {k₂ d : ℕ} (hk₂ : 1 ≤ k₂) (hd : 3 ≤ d)
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {bk : BetheKernel Ω} (e₂ : Fin (k₂ + 1) ≃ Ω × Ω) {U₀ : Set ℂ} {t : ℝ}
    (hk : SafeBetheKernel bk t) (hloc : LocalProfileMomentsProp d bk e₂ U₀ t)
    (hov : PlantedOverlapExpHyp bk d t)
    {r_w C_w : ℝ} (hr_w : 0 < r_w) (hC_w : 0 ≤ C_w)
    (hwt : ∀ z ∈ Metric.ball (t : ℂ) r_w, ∀ {n : ℕ} (g : RegPairing d n),
      SimpleGraph.IsPairing g → ∀ σ : Fin n → Ω,
        ‖normConfigWeightPairing bk g z σ‖ ≤
          partialConfigWeight bk g t σ * Real.exp (C_w * ‖z - (t : ℂ)‖ * (n : ℝ))) :
    ∃ (B : Set (Ω → Ω → ℝ)) (r₁ γ M_a : ℝ) (E : ∀ n, Set (RegPairing d n))
      (pkg : LocalMomentsPkg bk d U₀ t B),
      0 < r₁ ∧ r₁ < pkg.r₀ ∧ 0 < γ ∧ 0 < M_a ∧ HasTruncBounds bk d B E t r₁ γ M_a := by
  have : Nonempty Ω := hk.nonempty
  obtain ⟨δ₀, c_gap, hδ₀, hc_gap, hbox⟩ := hloc
  obtain ⟨a, b, hx_mem, hbox_sub, _⟩ := exists_openOverlapBox_centered e₂ hk.π_sum hδ₀ isOpen_univ
    (Set.mem_univ _)
  let B : Set (Ω → Ω → ℝ) := openOverlapBox e₂ a b
  obtain ⟨η, hη_pos, hη_sub⟩ :=
    rssc_exists_eta_of_mem_openBox hk₂ e₂ (fun a ↦ (bk.π (t : ℂ) a).re) hx_mem
  obtain ⟨r₀, sqrtDetR₁, sqrtDetTensor, hr₀, hr₀_U₀, hsqrtR₁_diff, hsqrtT_diff, _, hsqrtR₁_pos,
      hsqrtT_pos, _, hsqrtT_sq, _, _, hfirst_lim, hfirst_ne, hratio_lim, hgap_er⟩ :=
    hbox a b hx_mem hbox_sub
  let pkg : LocalMomentsPkg bk d U₀ t B :=
    ⟨r₀, sqrtDetR₁, sqrtDetTensor, hr₀, hr₀_U₀, hsqrtR₁_diff, hsqrtT_diff, hsqrtR₁_pos,
      hsqrtT_pos, hsqrtT_sq, hfirst_lim, hfirst_ne, hratio_lim⟩
  obtain ⟨c_star, C_star, M_a, hc_star, hC_star, hM_a, hcomp_bds⟩ :=
    rssc_localMoments_compact_bounds pkg (r_sub := r₀ / 2) (half_pos hr₀) (half_lt_self hr₀)
  obtain ⟨C_prof, c_prof, A_prof, hC_prof, hc_prof, hA_prof, hprof_tail⟩ :=
    pairedLocalMeasure_profile_tail_of_quad_gap (d := d) (Ω := Ω) (by omega) hc_star hc_gap
  obtain ⟨c_conc, hc_conc, hstep2⟩ :=
    quantitative_three_truncation_errors (d := d) (Ω := Ω) hC_prof hc_prof hA_prof hC_star
  obtain ⟨L_lip, hL_lip, hlip⟩ := safeBetheKernel_log_partialPartitionFn_edgeLip (d := d) hk
  obtain ⟨c_ov, hc_ov, n₀, _, hov_bd⟩ := hov η hη_pos
  have hP_nn : ∀ x y : Ω, 0 ≤ (bk.P (t : ℂ) x y).re := fun x y ↦ by
    rw [hk.P_eq x y]
    exact mul_nonneg (mul_nonneg (hk.π_nonneg x) (hk.π_nonneg y)) (hk.M_nonneg x y)
  have hgap_t : ∀ (ρ : Ω × Ω → ℝ) (Q : (Ω × Ω) → (Ω × Ω) → ℝ),
      IsEdgeMarginal ρ Q → (fun x y ↦ ρ (x, y)) ∈ B →
      (∀ p q, (bk.P (t : ℂ) p.1 q.1).re * (bk.P (t : ℂ) p.2 q.2).re = 0 → Q p q = 0) →
      profileBetheRate d
        (fun p ↦ (bk.π (t : ℂ) p.1).re * (bk.π (t : ℂ) p.2).re)
        (fun p q ↦ (bk.P (t : ℂ) p.1 q.1).re * (bk.P (t : ℂ) p.2 q.2).re) ρ Q ≤
        -c_gap * ((∑ p : Ω × Ω, (ρ p - (bk.π (t : ℂ) p.1).re * (bk.π (t : ℂ) p.2).re) ^ 2) +
          ∑ p : Ω × Ω, ∑ q : Ω × Ω,
            (Q p q - (bk.P (t : ℂ) p.1 q.1).re * (bk.P (t : ℂ) p.2 q.2).re) ^ 2) := by
    intro ρ Q hmarg hρB hsupp
    have h1 := hgap_er t t (Metric.mem_ball_self hr₀) (Metric.mem_ball_self hr₀)
      hk.P_real hk.P_real hP_nn hP_nn ρ Q hmarg hρB
    rw [pairedBetheRateEReal, profileBetheRateEReal, ite_eq_left hsupp] at h1
    exact EReal.coe_le_coe_iff.mp h1
  have hadm_ev : ∀ᶠ n : ℕ in admissibleFilter d, AdmissibleN d n :=
    Filter.mem_inf_of_right (Filter.mem_principal_self _)
  have hev_step2 : ∀ᶠ n : ℕ in admissibleFilter d,
      0 < partialLocalSecondMomentMean d n bk B t ∧
      partialLocalSecondMomentMean d n bk B t / (partialFirstMoment d n (d * n / 2) bk t) ^ 2 ≤
        C_star ∧
      (open scoped Classical in
        ∫ y, (∑ τ : Fin n → Ω,
          if empiricalOverlap y.2 τ ∉ B then partialGibbsProb bk y.1 t τ else 0)
          ∂plantedMeasure d n bk t) ≤ Real.exp (-2 * (c_ov / 2) * (n : ℝ)) ∧
      (∀ r : ℝ, 0 < r →
        (pairedLocalMeasure d n bk B t).real
          {y | r < profileL1Dist (profileOf y.1 y.2) (pairedProfileCenter d bk t)} ≤
          C_prof * ((n : ℝ) + 1) ^ A_prof * Real.exp (-c_prof * (n : ℝ) * r ^ 2)) := by
    filter_upwards [hcomp_bds, hadm_ev, Filter.mem_inf_of_left (eventually_ge_atTop n₀)]
      with n hcb hadm hn₀
    have hn1 : 1 ≤ n := by have := hadm.2.1; omega
    obtain ⟨hS_ge, hCn_le, _⟩ := hcb (Metric.mem_closedBall_self (half_pos hr₀).le) hk
    refine ⟨hc_star.trans_le hS_ge, hCn_le, ?_, hprof_tail hk B hn1 hadm.2.2 hS_ge hgap_t⟩
    exact ((rssc_planted_nonB_overlap_le_two_replica hadm.2.2 hk B hη_sub).trans
      (hov_bd n hn₀ hadm.2.2)).trans_eq (by congr 1; ring)
  obtain ⟨hc_exp_raw, herr_ev⟩ := hstep2 hk B hL_lip (half_pos hc_ov) hlip hev_step2
  let ε_cut : ℝ := (c_ov / 2) / 2
  let c_exp : ℝ := (1 / 2) * min ε_cut (min (2 * (c_ov / 2) - ε_cut)
    (c_conc * ε_cut ^ 2 / L_lip ^ 2))
  have hc_exp : 0 < c_exp := hc_exp_raw
  let r₁ : ℝ := min (min (r₀ / 2) r_w) (c_exp / (4 * (C_w + 1)))
  have hr₁ : 0 < r₁ := lt_min (lt_min (half_pos hr₀) hr_w) (by positivity)
  have hr₁_lt : r₁ < r₀ := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr₀)
  let δ : ℝ := c_exp / 4
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  let E : ∀ n, Set (RegPairing d n) := fun n ↦
    {g | partialPartitionFn bk g t ≤
      partialFirstMoment d n (d * n / 2) bk t * Real.exp (ε_cut * (n : ℝ))}
  refine ⟨B, r₁, c_exp - 2 * δ, M_a, E, pkg, hr₁, hr₁_lt, by dsimp only [δ]; linarith, hM_a, ?_⟩
  filter_upwards [herr_ev, hcomp_bds, hadm_ev] with n herr hcb hadm
  refine holomorphic_truncation_of_real_errors hadm.2.2 hk B (E n) (D := Metric.ball (t : ℂ) r₁)
    (c_tr := c_exp) (δ := δ) (M_a := M_a) hδ.le hM_a herr ?_ ?_
  · intro z hz g hg σ
    have hz_rw : z ∈ Metric.ball (t : ℂ) r_w :=
      Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hz
    have hz_dist : ‖z - (t : ℂ)‖ ≤ c_exp / (4 * (C_w + 1)) := by
      have h1 : ‖z - (t : ℂ)‖ < r₁ := by simpa [Metric.mem_ball, Complex.dist_eq] using hz
      exact h1.le.trans (min_le_right _ _)
    have hCw_le : C_w * ‖z - (t : ℂ)‖ ≤ δ := by
      have h1 := mul_le_mul_of_nonneg_left hz_dist hC_w
      have h2 : C_w / (C_w + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have h3 : C_w * (c_exp / (4 * (C_w + 1))) = (C_w / (C_w + 1)) * δ := by
        dsimp only [δ]; field_simp [show C_w + 1 ≠ 0 by linarith]
      nlinarith
    exact (hwt z hz_rw g hg σ).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCw_le (Nat.cast_nonneg n)))
      (hk.partialConfigWeight_nonneg g σ))
  · intro z hz
    exact (hcb (Metric.mem_closedBall_self (half_pos hr₀).le) hk).2.2 z
      (Metric.ball_subset_closedBall
        (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hz))

end GenericTruncationRSSC

/-! ### 2. Positive-Parameter Hardcore and Antiferromagnetic Potts (Lemma 4.21 & Theorem 5.1) -/

section PositiveParameterRSSC

private lemma hardcoreKernel_P_star (d : ℕ) (z : ℂ) (a b : Bool) :
    (hardcoreKernel d).P (star z) a b = star ((hardcoreKernel d).P z a b) := by
  cases a <;> cases b <;> simp [hardcoreKernel]

/-- Complex conjugation symmetry of the Potts Bethe kernel `P`. -/
theorem rssc_pottsKernel_P_star (d q : ℕ) (z : ℂ) (a b : Fin q) :
    (pottsKernel d q).P (star z) a b = star ((pottsKernel d q).P z a b) := by
  by_cases h : a = b <;> simp [pottsKernel, h]

/-- Holomorphicity of each entry `(pottsKernel d q).P z a b` away from `q - 1 + z = 0`. -/
theorem rssc_potts_differentiableOn_P {d q : ℕ} (hq : 2 ≤ q) {D : Set ℂ}
    (hD : D ⊆ {z : ℂ | (q : ℂ) - 1 + z ≠ 0}) (a b : Fin q) :
    DifferentiableOn ℂ (fun z ↦ (pottsKernel d q).P z a b) D := by
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  intro z hz
  have hden : DifferentiableAt ℂ (fun w : ℂ ↦ (q : ℂ) * ((q : ℂ) - 1 + w)) z :=
    (differentiableAt_const _).fun_mul ((differentiableAt_const _).fun_add differentiableAt_fun_id)
  have hden_ne : (q : ℂ) * ((q : ℂ) - 1 + z) ≠ 0 := mul_ne_zero hqC (hD hz)
  by_cases hab : a = b
  · simpa only [pottsKernel, hab, ↓reduceIte] using
      (differentiableAt_fun_id.fun_div hden hden_ne).differentiableWithinAt
  · simpa only [pottsKernel, hab, ↓reduceIte] using
      ((differentiableAt_const (1 : ℂ)).fun_div hden hden_ne).differentiableWithinAt

/-- Real-line kernel regularity data for the antiferromagnetic Potts model at `s ∈ [0, 1]`. -/
theorem rssc_potts_real_kernel_data {d q : ℕ} (hq : 2 ≤ q) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hKS_s : StrictKS (pottsKernel d q) d s) : RealKernelAt (pottsKernel d q) d s := by
  have hqR : (2 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq
  have hdenR : (0 : ℝ) < (q : ℝ) - 1 + s := by linarith
  refine ⟨fun _ ↦ 1 / (q : ℝ),
    Matrix.of fun a b ↦ (if a = b then s else 1) / ((q : ℝ) * ((q : ℝ) - 1 + s)),
    fun a b ↦ by simp only [pottsKernel, Matrix.of_apply]; split_ifs <;> push_cast <;> rfl,
    fun a b ↦ by simp only [Matrix.of_apply]; split_ifs <;> positivity,
    fun _ ↦ by positivity,
    by simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (by linarith : (q : ℝ) ≠ 0)],
    by ext a b; simp [eq_comm],
    fun a ↦ by
      have hsum : (∑ b : Fin q, if a = b then s else (1 : ℝ)) = (q : ℝ) - 1 + s := by
        rw [show (∑ b : Fin q, if a = b then s else (1 : ℝ)) =
            (∑ b : Fin q, if b = a then s - 1 else 0) + ∑ _b : Fin q, (1 : ℝ) by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun b _ ↦ by by_cases h : a = b <;> simp [h, eq_comm]]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul, mul_one]; ring
      simp only [Matrix.of_apply, ← Finset.sum_div, hsum]
      field_simp [(by linarith : (q : ℝ) ≠ 0), hdenR.ne'],
    fun _ hκ ↦ potts_nonconstant_eigenvalue_nonpos d hq hs0 hs1 hκ, hKS_s⟩

/-- Monotonicity of `HasTruncBounds` with respect to shrinking the disk radius. -/
theorem rssc_hasTruncBounds_mono_radius {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {bk : BetheKernel Ω} {d : ℕ} {B : Set (Ω → Ω → ℝ)} {E : ∀ n, Set (RegPairing d n)}
    {t₀ r₁ r₂ γ M_a : ℝ} (hle : r₁ ≤ r₂) (h : HasTruncBounds bk d B E t₀ r₂ γ M_a) :
    HasTruncBounds bk d B E t₀ r₁ γ M_a :=
  h.mono fun _ hn z hz w hw ↦
    hn z (Metric.ball_subset_ball hle hz) w (Metric.ball_subset_ball hle hw)

/-- **Hardcore Model (`α ∈ (0, 1/2)`): Lemma 4.21 (`eq:holomorphic-truncation`) and Theorem 5.1
pointwise zero-freeness** from `StrictKS` and `PlantedOverlapExpHyp` (Lemma 5.6). -/
theorem hardcore_truncation_and_zero_free_of_overlap {d : ℕ} (hd : 3 ≤ d) {α : ℝ}
    (hα : 0 < α) (hα2 : α < 1 / 2) (hKS : StrictKS (hardcoreKernel d) d α)
    (hov : PlantedOverlapExpHyp (hardcoreKernel d) d α) :
    (∃ (B : Set (Bool → Bool → ℝ)) (r γ M_a : ℝ), 0 < r ∧ 0 < γ ∧ 0 < M_a ∧
      ∃ E : ∀ n : ℕ, Set (RegPairing d n), ∀ᶠ n : ℕ in admissibleFilter d,
        ∀ z ∈ Metric.ball (α : ℂ) r, ∀ w ∈ Metric.ball (α : ℂ) r,
          ‖(∫ g, truncatedPartitionFn (hardcoreKernel d) (E n) g z ∂cmMeasure d n) -
              cmFirstMoment d n (hardcoreKernel d) z‖ ≤
            M_a * Real.exp (-γ * (n : ℝ)) * ‖cmFirstMoment d n (hardcoreKernel d) z‖ ∧
          ‖(∫ g, truncatedPartitionFn (hardcoreKernel d) (E n) g z *
                truncatedPartitionFn (hardcoreKernel d) (E n) g w ∂cmMeasure d n) -
              cmLocalSecondMoment d n (hardcoreKernel d) B z w‖ ≤
            M_a ^ 2 * Real.exp (-γ * (n : ℝ)) *
              ‖cmFirstMoment d n (hardcoreKernel d) z *
                cmFirstMoment d n (hardcoreKernel d) w‖ ∧
          ‖open scoped Classical in
            ∫ g, (if g ∈ E n then
              normPartitionFnPairing (hardcoreKernel d) g z *
                normPartitionFnPairing (hardcoreKernel d) g w -
              localSecondMomentPairing (hardcoreKernel d) B g z w else 0) ∂cmMeasure d n‖ ≤
            M_a ^ 2 * Real.exp (-γ * (n : ℝ)) *
              ‖cmFirstMoment d n (hardcoreKernel d) z *
                cmFirstMoment d n (hardcoreKernel d) w‖) ∧
    (∃ r > 0, Tendsto (fun n ↦ (rrgMeasure d n).real
      {G : SimpleGraph (Fin n) | ∀ z ∈ Metric.closedBall (α : ℂ) r, hardcoreZ d G z ≠ 0})
      (admissibleFilter d) (𝓝 1)) := by
  let e₂ : Fin 4 ≃ Bool × Bool :=
    (Fintype.equivFinOfCardEq (by decide : Fintype.card (Bool × Bool) = 4)).symm
  obtain ⟨r_w, C_w, hr_w, hC_w, hwt⟩ := weight_perturbation_hardcore d hα hα2
  obtain ⟨B, r_tr, γ, M_a, E, pkg, hr_tr, hr_tr_lt, hγ, hM_a, htrunc⟩ :=
    holomorphic_truncation_of_local_and_overlap (by omega) hd e₂
      (safeBetheKernel_hardcore d hα hα2)
      (lem_local_profile_moments_hardcore hd hα hα2 hKS e₂) hov hr_w hC_w.le hwt
  obtain ⟨r_B3, hr_B3, hπ_B3, hB3, hdelta_ne⟩ := hardcore_cycleFactor_B3_and_ne_zero hd hα hα2 hKS
  have hks_cont : ContinuousAt (fun s : ℝ ↦ ((d : ℝ) - 1) * (s / (1 - s)) ^ 2) α :=
    continuousAt_const.mul ((continuousAt_id.div (continuousAt_const.sub continuousAt_id)
      (by change (1 : ℝ) - α ≠ 0; linarith)).pow 2)
  obtain ⟨r_ks, hr_ks, hks_ball⟩ := Metric.eventually_nhds_iff.mp
    (hks_cont.eventually (gt_mem_nhds ((strictKS_hardcore_iff d hα hα2).mp hKS)))
  let r₁ : ℝ := min (min r_tr r_B3) (min (min α (1 / 2 - α)) r_ks)
  have hr₁ : 0 < r₁ :=
    lt_min (lt_min hr_tr hr_B3) (lt_min (lt_min hα (by linarith)) hr_ks)
  have hr₁_tr : r₁ ≤ r_tr := (min_le_left _ _).trans (min_le_left _ _)
  have hr₁_B3 : r₁ ≤ r_B3 := (min_le_left _ _).trans (min_le_right _ _)
  have hr₁_α : r₁ ≤ α := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hr₁_half : r₁ ≤ 1 / 2 - α :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hr₁_ks : r₁ ≤ r_ks := (min_le_right _ _).trans (min_le_right _ _)
  let hdata : TruncatedRSSCData (hardcoreKernel d) d α :=
    rsscBuildTruncatedRSSCDataOfTruncation hd pkg (hr₁_tr.trans_lt hr_tr_lt) hr₁ Set.Subset.rfl
      Metric.isOpen_ball (Metric.mem_ball_self hr₁)
      (fun s hs ↦ by
        rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs]
        simpa [Metric.mem_ball, Real.dist_eq] using hs)
      (hardcoreKernel_P_star d)
      (fun a b ↦ by
        cases a <;> cases b
        · exact (differentiableOn_const 1).sub ((differentiableOn_const 2).mul differentiableOn_id)
        · exact differentiableOn_id
        · exact differentiableOn_id
        · exact differentiableOn_const 0)
      (fun z hz a ↦ hπ_B3 z (Metric.ball_subset_closedBall (Metric.ball_subset_ball hr₁_B3 hz)) a)
      (fun K hK ↦ hB3 K (hK.trans (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall hr₁_B3))))
      (fun ℓ hℓ z hz ↦ hdelta_ne ℓ hℓ z
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball hr₁_B3 hz)))
      (fun s hs ↦ by
        have hdist : |s - α| < r₁ := by simpa [Metric.mem_ball, Real.dist_eq] using hs
        have hs0 : 0 < s := by linarith [(abs_lt.mp hdist).1]
        have hs2 : s < 1 / 2 := by linarith [(abs_lt.mp hdist).2]
        have hKS_s := (strictKS_hardcore_iff d hs0 hs2).mpr
          (hks_ball (by rw [Real.dist_eq]; exact hdist.trans_le hr₁_ks))
        refine ⟨fun a ↦ if a then s else 1 - s,
          Matrix.of fun a b ↦ match a, b with
            | false, false => 1 - 2 * s | true, true => 0 | _, _ => s,
          fun a b ↦ by cases a <;> cases b <;> simp [hardcoreKernel],
          fun a b ↦ by cases a <;> cases b <;> simp <;> linarith,
          fun a ↦ by cases a <;> simp <;> linarith, by simp,
          by ext a b; cases a <;> cases b <;> rfl,
          fun a ↦ by cases a <;> simp; ring,
          fun _ hκ ↦ hardcore_nonconstant_eigenvalue_nonpos d hs0 hs2 hκ, hKS_s⟩)
      hγ hM_a (rssc_hasTruncBounds_mono_radius hr₁_tr htrunc)
  exact ⟨⟨B, r_tr, γ, M_a, hr_tr, hγ, hM_a, E, htrunc⟩,
    hardcore_pointwise_zero_free_of_truncated_rssc hd hα hα2 hdata⟩

/-- **Positive-Parameter Antiferromagnetic Potts Model (`β ∈ (0, 1)`, `q ≥ 2`): Lemma 4.21
(`eq:holomorphic-truncation`) and Theorem 5.1 pointwise zero-freeness** from `StrictKS` and
`PlantedOverlapExpHyp` (Lemma 5.6). -/
theorem potts_pos_truncation_and_zero_free_of_overlap {d q : ℕ} (hd : 3 ≤ d) (hq : 2 ≤ q)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hKS : StrictKS (pottsKernel d q) d β)
    (hov : PlantedOverlapExpHyp (pottsKernel d q) d β) :
    (∃ (B : Set (Fin q → Fin q → ℝ)) (r γ M_a : ℝ), 0 < r ∧ 0 < γ ∧ 0 < M_a ∧
      ∃ E : ∀ n : ℕ, Set (RegPairing d n), ∀ᶠ n : ℕ in admissibleFilter d,
        ∀ z ∈ Metric.ball (β : ℂ) r, ∀ w ∈ Metric.ball (β : ℂ) r,
          ‖(∫ g, truncatedPartitionFn (pottsKernel d q) (E n) g z ∂cmMeasure d n) -
              cmFirstMoment d n (pottsKernel d q) z‖ ≤
            M_a * Real.exp (-γ * (n : ℝ)) * ‖cmFirstMoment d n (pottsKernel d q) z‖ ∧
          ‖(∫ g, truncatedPartitionFn (pottsKernel d q) (E n) g z *
                truncatedPartitionFn (pottsKernel d q) (E n) g w ∂cmMeasure d n) -
              cmLocalSecondMoment d n (pottsKernel d q) B z w‖ ≤
            M_a ^ 2 * Real.exp (-γ * (n : ℝ)) *
              ‖cmFirstMoment d n (pottsKernel d q) z *
                cmFirstMoment d n (pottsKernel d q) w‖ ∧
          ‖open scoped Classical in
            ∫ g, (if g ∈ E n then
              normPartitionFnPairing (pottsKernel d q) g z *
                normPartitionFnPairing (pottsKernel d q) g w -
              localSecondMomentPairing (pottsKernel d q) B g z w else 0) ∂cmMeasure d n‖ ≤
            M_a ^ 2 * Real.exp (-γ * (n : ℝ)) *
              ‖cmFirstMoment d n (pottsKernel d q) z *
                cmFirstMoment d n (pottsKernel d q) w‖) ∧
    (∃ r > 0, Tendsto (fun n ↦ (rrgMeasure d n).real
      {G : SimpleGraph (Fin n) | ∀ z ∈ Metric.closedBall (β : ℂ) r, pottsPartitionFn G q z ≠ 0})
      (admissibleFilter d) (𝓝 1)) := by
  have hqq : 4 ≤ q * q := by nlinarith
  let k₂ : ℕ := q * q - 1
  have hk₂_card : Fintype.card (Fin q × Fin q) = k₂ + 1 := by
    simp only [Fintype.card_prod, Fintype.card_fin, k₂]; omega
  let e₂ : Fin (k₂ + 1) ≃ Fin q × Fin q := (Fintype.equivFinOfCardEq hk₂_card).symm
  obtain ⟨r_w, C_w, hr_w, hC_w, hwt⟩ := weight_perturbation_potts_pos d hq hβ0 hβ1.le
  obtain ⟨B, r_tr, γ, M_a, E, pkg, hr_tr, hr_tr_lt, hγ, hM_a, htrunc⟩ :=
    holomorphic_truncation_of_local_and_overlap (by dsimp only [k₂]; omega) hd e₂
      (safeBetheKernel_potts d hq hβ0 hβ1.le)
      (lem_local_profile_moments_potts hd hq hβ0.le hβ1.le hKS e₂) hov hr_w hC_w hwt
  obtain ⟨r_B3, hr_B3, hπ_B3, hB3, hdelta_ne⟩ :=
    potts_cycleFactor_B3_and_ne_zero hd hq hβ0.le hβ1.le hKS
  have hqR : (2 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq
  have hks_cont :
      ContinuousAt (fun s : ℝ ↦ ((d : ℝ) - 1) * ((1 - s) / ((q : ℝ) - 1 + s)) ^ 2) β :=
    continuousAt_const.mul (((continuousAt_const.sub continuousAt_id).div
      (continuousAt_const.add continuousAt_id)
      (by change ((q : ℝ) - 1) + β ≠ 0; linarith)).pow 2)
  obtain ⟨r_ks, hr_ks, hks_ball⟩ := Metric.eventually_nhds_iff.mp
    (hks_cont.eventually (gt_mem_nhds ((strictKS_potts_iff d hq hβ0.le hβ1.le).mp hKS)))
  let r₁ : ℝ := min (min r_tr r_B3) (min (min β (1 - β)) r_ks)
  have hr₁ : 0 < r₁ :=
    lt_min (lt_min hr_tr hr_B3) (lt_min (lt_min hβ0 (by linarith)) hr_ks)
  have hr₁_tr : r₁ ≤ r_tr := (min_le_left _ _).trans (min_le_left _ _)
  have hr₁_B3 : r₁ ≤ r_B3 := (min_le_left _ _).trans (min_le_right _ _)
  have hr₁_β : r₁ ≤ β := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hr₁_1β : r₁ ≤ 1 - β := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hr₁_ks : r₁ ≤ r_ks := (min_le_right _ _).trans (min_le_right _ _)
  let hdata : TruncatedRSSCData (pottsKernel d q) d β :=
    rsscBuildTruncatedRSSCDataOfTruncation hd pkg (hr₁_tr.trans_lt hr_tr_lt) hr₁ Set.Subset.rfl
      Metric.isOpen_ball (Metric.mem_ball_self hr₁)
      (fun s hs ↦ by
        rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs]
        simpa [Metric.mem_ball, Real.dist_eq] using hs)
      (rssc_pottsKernel_P_star d q)
      (rssc_potts_differentiableOn_P hq ((Metric.ball_subset_ball (hr₁_tr.trans hr_tr_lt.le)).trans
        pkg.hr₀_U₀))
      (fun z hz a ↦ hπ_B3 z (Metric.ball_subset_closedBall (Metric.ball_subset_ball hr₁_B3 hz)) a)
      (fun K hK ↦ hB3 K (hK.trans (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall hr₁_B3))))
      (fun ℓ hℓ z hz ↦ hdelta_ne ℓ hℓ z
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball hr₁_B3 hz)))
      (fun s hs ↦ by
        have hdist : |s - β| < r₁ := by simpa [Metric.mem_ball, Real.dist_eq] using hs
        have hs0 : 0 < s := by linarith [(abs_lt.mp hdist).1]
        have hs1 : s < 1 := by linarith [(abs_lt.mp hdist).2]
        exact rssc_potts_real_kernel_data hq hs0.le hs1.le
          ((strictKS_potts_iff d hq hs0.le hs1.le).mpr
            (hks_ball (by rw [Real.dist_eq]; exact hdist.trans_le hr₁_ks))))
      hγ hM_a (rssc_hasTruncBounds_mono_radius hr₁_tr htrunc)
  exact ⟨⟨B, r_tr, γ, M_a, hr_tr, hγ, hM_a, E, htrunc⟩,
    potts_pointwise_zero_free_of_truncated_rssc hd hq hβ0.le hdata⟩

end PositiveParameterRSSC

end Papers.arxiv_2610_40510
