module
/- Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0). -/

public import Papers.arxiv_2610_40510.SpinModels
public import Papers.arxiv_2610_40510.HolomorphicRSSC
public import Papers.arxiv_2610_40510.JansonSSC
public import Papers.arxiv_2610_40510.ReinforcedSSC
public import Papers.arxiv_2610_40510.RSMeasureProperties
public import Papers.arxiv_2610_40510.ShortCycleFactors
public import Papers.arxiv_2610_40510.CountingFPTAS
public import Papers.arxiv_2610_40510.VariationalConditions
public import Papers.arxiv_2610_40510.ThresholdAsymptotics

import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Truncation-to-Zero-Freeness, Janson-SSC Coloring RS, and Section 5.3–5.4 Master Assembly

Formalizes the complete assembly pipeline from Lemma 4.21 (`lem:graph-truncation`) and Lemma 5.5
to pointwise complex zero-freeness (Theorem 5.1 / Section 5.3), the proper-coloring replica
symmetry converse (Lemma 4.26 / Section 4.4), and all main zero-free and deterministic approximate
counting results (Theorems 1.2 & 1.4, Corollaries 1.3, 1.5, 1.6, 1.7 / Section 5.4) of
Chen–Wang–Zhang (arXiv:2610.40510v2).

1. **Admissible Sequence Enumeration & Conditioning Bridge**: `admissibleSeq` enumerates
   `{n | AdmissibleN d n}` strictly monotonically, giving an exact `atTop`–`admissibleFilter d`
   equivalence together with exact probability and expectation identities relating `rrgMeasure d n`
   to `cmMeasure d n` conditioned on `SimpleGraph.IsSimplePairing` (equivalently
   `shortCycleCount d n 1 = 0 ∧ shortCycleCount d n 2 = 0`).
2. **Section 5.3 Assembly (`TruncatedRSSCData`, `pointwise_zero_free_of_truncated_rssc`)**:
   packages the outputs of Lemma 4.21 + Lemma 5.5 and feeds them through Theorem 3.2
   (`reinforced_small_subgraph_conditioning_zero_free`) and `(B1)`
   (`cm_shortCycles_tendsto_poisson`) to derive pointwise `whp` zero-freeness on a closed complex
   disk for any `BetheKernel`, specializing to `hardcoreZ` and `pottsPartitionFn`.
3. **Section 4.4 / Lemma 4.26 Assembly (`TruncatedRealSSCData`,
   `pos_and_overlap_concentration_of_truncated_ssc`,
   `coloring_rs_and_colorable_of_truncated_ssc`)**: feeds real-line truncation and overlap-error
   data into Theorem 3.6 (`janson_ssc_lower_tail_given_simple`) and Lemma 4.18
   (`isReplicaSymmetric_of_overlap_concentration`) to establish `whp` `q`-colorability and
   `IsReplicaSymmetric (pottsKernel d q) d 0`.
4. **Section 5.4 Master Assembly Wrappers**: proves `coloring_betaRSB_eq_zero_of_lt_dRSB` and
   assembles Theorems 1.2 & 1.4 and Corollaries 1.3, 1.5, 1.6, 1.7 from pointwise variational
   zero-freeness (Theorem 5.1).
-/

public section

namespace Papers.arxiv_2610_40510

open Complex Filter MeasureTheory Metric ProbabilityTheory Set TopologicalSpace Topology
open TauCeti.HolomorphicFunctions (extend extend_apply)
open scoped BigOperators ENNReal Finset ProbabilityTheory

/-! ### 1. Admissible Sequence Enumeration and Configuration-Model Conditioning Bridge -/

section AdmissibleBridge

/-- Strictly increasing enumeration of `{n : ℕ | AdmissibleN d n}` for `d ≥ 3`:
`(d + 1) + k` when `d` is even, and `(d + 1) + 2 * k` when `d` is odd. -/
@[expose] def admissibleSeq (d k : ℕ) : ℕ :=
  if Even d then (d + 1) + k else (d + 1) + 2 * k

theorem admissibleSeq_strictMono (d : ℕ) : StrictMono (admissibleSeq d) := by
  intro a b hab
  unfold admissibleSeq
  split_ifs <;> omega

theorem admissibleSeq_admissible {d : ℕ} (hd : 3 ≤ d) (k : ℕ) :
    AdmissibleN d (admissibleSeq d k) := by
  unfold admissibleSeq
  split_ifs with hev
  · exact ⟨hd, by omega, hev.mul_right _⟩
  · refine ⟨hd, by omega, Even.mul_left ?_ d⟩
    rcases Nat.not_even_iff_odd.mp hev with ⟨m, hm⟩
    exact ⟨m + 1 + k, by omega⟩

theorem exists_admissibleSeq_eq {d n : ℕ} (hadm : AdmissibleN d n) :
    ∃ k : ℕ, admissibleSeq d k = n := by
  unfold admissibleSeq
  split_ifs with hev
  · exact ⟨n - (d + 1), by have := hadm.2.1; omega⟩
  · have hodd : Odd d := Nat.not_even_iff_odd.mp hev
    have hevn : Even n := (Nat.even_mul.mp hadm.2.2).resolve_left hev
    rcases hodd with ⟨m, hm⟩
    rcases hevn with ⟨r, hr⟩
    have := hadm.2.1
    exact ⟨r - (m + 1), by omega⟩

theorem admissibleSeq_tendsto {d : ℕ} (hd : 3 ≤ d) :
    Tendsto (admissibleSeq d) atTop (admissibleFilter d) := by
  rw [admissibleFilter, tendsto_inf]
  exact ⟨(admissibleSeq_strictMono d).tendsto_atTop,
    tendsto_principal.mpr (Eventually.of_forall (admissibleSeq_admissible hd))⟩

/-- Exact equivalence between limits along `admissibleFilter d` and limits along `admissibleSeq d`
at `atTop` (`d ≥ 3`). -/
theorem tendsto_admissibleFilter_iff_comp_admissibleSeq {α : Type*} [TopologicalSpace α]
    {f : ℕ → α} {d : ℕ} (hd : 3 ≤ d) {a : α} :
    Tendsto f (admissibleFilter d) (𝓝 a) ↔
      Tendsto (fun k ↦ f (admissibleSeq d k)) atTop (𝓝 a) := by
  constructor
  · exact fun hf ↦ hf.comp (admissibleSeq_tendsto hd)
  · intro hf
    rw [tendsto_admissibleFilter_iff]
    intro s hs
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hf.eventually hs)
    refine ⟨admissibleSeq d K, fun n hn hadm ↦ ?_⟩
    obtain ⟨k, rfl⟩ := exists_admissibleSeq_eq hadm
    have hKk : K ≤ k := by
      by_contra hlt; push Not at hlt
      exact not_le_of_gt (admissibleSeq_strictMono d hlt) hn
    exact hK k hKk

/-- Exact eventuality bridge between `admissibleFilter d` and `admissibleSeq d` (`d ≥ 3`). -/
theorem eventually_admissibleFilter_iff_comp_admissibleSeq {P : ℕ → Prop} {d : ℕ} (hd : 3 ≤ d) :
    (∀ᶠ n in admissibleFilter d, P n) ↔ ∀ᶠ k in atTop, P (admissibleSeq d k) := by
  constructor
  · exact fun h ↦ (admissibleSeq_tendsto hd).eventually h
  · intro h
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp h
    rw [admissibleFilter, Filter.eventually_inf_principal]
    refine Filter.eventually_atTop.mpr ⟨admissibleSeq d K, fun n hn hadm ↦ ?_⟩
    obtain ⟨k, rfl⟩ := exists_admissibleSeq_eq hadm
    have hKk : K ≤ k := by
      by_contra hlt; push Not at hlt
      exact not_le_of_gt (admissibleSeq_strictMono d hlt) hn
    exact hK k hKk

/-- Exact conditioning identity relating `rrgMeasure d n` to `cmMeasure d n` on
`SimpleGraph.IsSimplePairing`. -/
theorem rrgMeasure_real_eq_cmMeasure_div {d n : ℕ} (A : Set (SimpleGraph (Fin n))) :
    (rrgMeasure d n).real A =
      (cmMeasure d n).real {g : RegPairing d n |
        SimpleGraph.pairingToSimpleGraph g ∈ A ∧ SimpleGraph.IsSimplePairing g} /
      (cmMeasure d n).real {g : RegPairing d n | SimpleGraph.IsSimplePairing g} := by
  let _ := instMeasurableSpaceRegPairing d n
  let _ := instDiscreteMeasurableSpaceRegPairing d n
  have hS_meas : MeasurableSet {g : RegPairing d n | SimpleGraph.IsSimplePairing g} := trivial
  have hA_meas : MeasurableSet A := (Set.toFinite A).measurableSet
  rw [← map_cond_isSimplePairing_cmMeasure d n, Measure.real,
    Measure.map_apply (measurable_of_countable _) hA_meas,
    ProbabilityTheory.cond_apply hS_meas, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← Measure.real, ← Measure.real, inv_mul_eq_div]
  congr 2; ext g; simp [Set.mem_inter_iff, and_comm]

/-- Exact conditioning identity relating `rrgMeasure d n` to `cmMeasure d n` conditioned on
`shortCycleCount d n 1 = 0 ∧ shortCycleCount d n 2 = 0`. -/
theorem rrgMeasure_real_eq_cmMeasure_shortCycles_div {d n : ℕ} (A : Set (SimpleGraph (Fin n))) :
    (rrgMeasure d n).real A =
      (cmMeasure d n).real {g : RegPairing d n |
        SimpleGraph.pairingToSimpleGraph g ∈ A ∧
        shortCycleCount d n 1 g = 0 ∧ shortCycleCount d n 2 g = 0} /
      (cmMeasure d n).real {g : RegPairing d n |
        shortCycleCount d n 1 g = 0 ∧ shortCycleCount d n 2 g = 0} := by
  rw [rrgMeasure_real_eq_cmMeasure_div]
  congr 1
  · congr 1; ext g; simp [shortCycleCount_one_two_eq_zero_iff_isSimplePairing]
  · congr 1; ext g; simp [shortCycleCount_one_two_eq_zero_iff_isSimplePairing]

/-- Exact expectation identity relating integrals under `rrgMeasure d n` to restricted integrals
under `cmMeasure d n` on `SimpleGraph.IsSimplePairing`. -/
theorem integral_rrgMeasure_eq_cmMeasure_div {d n : ℕ} (f : SimpleGraph (Fin n) → ℝ) :
    ∫ G, f G ∂rrgMeasure d n =
      (∫ g in {g : RegPairing d n | SimpleGraph.IsSimplePairing g},
        f (SimpleGraph.pairingToSimpleGraph g) ∂cmMeasure d n) /
      (cmMeasure d n).real {g : RegPairing d n | SimpleGraph.IsSimplePairing g} := by
  let _ := instMeasurableSpaceRegPairing d n
  let _ := instDiscreteMeasurableSpaceRegPairing d n
  rw [← map_cond_isSimplePairing_cmMeasure d n,
    integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable,
    ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv,
    ← Measure.real, smul_eq_mul, inv_mul_eq_div]

private lemma tendsto_rrg_prescribedDegreeSet' {d : ℕ} (hd : 3 ≤ d) :
    Tendsto (fun n ↦ (rrgMeasure d n).real (SimpleGraph.prescribedDegreeSet (fun _ : Fin n ↦ d)))
      (admissibleFilter d) (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_isProbabilityMeasure_rrgMeasure hd] with n _
  have hcompl :
      (rrgMeasure d n).real (SimpleGraph.prescribedDegreeSet (fun _ : Fin n ↦ d))ᶜ = 0 := by
    rw [Measure.real, rrgMeasure, SimpleGraph.uniformPrescribedDegreeMeasure_def,
      ProbabilityTheory.uniformOn, ProbabilityTheory.cond, smul_apply,
      Measure.restrict_apply (Set.toFinite _).measurableSet, Set.compl_inter_self, measure_empty,
      smul_zero, ENNReal.toReal_zero]
  have hadd := measureReal_add_measureReal_compl (μ := rrgMeasure d n)
    (s := SimpleGraph.prescribedDegreeSet (fun _ : Fin n ↦ d)) (Set.toFinite _).measurableSet
  rw [hcompl, add_zero, probReal_univ] at hadd
  exact hadd.symm

end AdmissibleBridge

/-! ### 2. Truncated Partition Function Interface and Section 5.3 RSSC Assembly -/

section TruncatedRSSC

open scoped Classical in
/-- Graph-truncated normalized partition function `Y_n(g, z) = 𝒵_g(z) · 1_{E_n}(g)`
(Lemma 4.21 / Section 5.3). -/
@[expose] noncomputable def truncatedNormZ {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω)
    {d n : ℕ} (E : Set (RegPairing d n)) (g : RegPairing d n) (z : ℂ) : ℂ :=
  if g ∈ E then normPartitionFnPairing bk g z else 0

/-- First moment `A_n(z) = 𝔼_{CM_{n,d}}[Y_n(z)]` of the truncated normalized partition function. -/
@[expose] noncomputable def truncatedFirstMoment {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω)
    {d n : ℕ} (E : Set (RegPairing d n)) (z : ℂ) : ℂ :=
  ∫ g, truncatedNormZ bk E g z ∂cmMeasure d n

private lemma differentiableOn_finset_prod {ι : Type*} (s : Finset ι)
    {f : ι → ℂ → ℂ} {D : Set ℂ} (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) D) :
    DifferentiableOn ℂ (fun z ↦ ∏ i ∈ s, f i z) D := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Holomorphicity of `normPartitionFnPairing bk g` on any domain `D` where `bk.P` is holomorphic
and `bk.π` is nowhere zero. -/
theorem differentiableOn_normPartitionFnPairing {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω)
    {d n : ℕ} (g : RegPairing d n) {D : Set ℂ}
    (hP : ∀ a b : Ω, DifferentiableOn ℂ (fun z ↦ bk.P z a b) D)
    (hπ : ∀ z ∈ D, ∀ a : Ω, bk.π z a ≠ 0) :
    DifferentiableOn ℂ (normPartitionFnPairing bk g) D := by
  have hπ_diff : ∀ a : Ω, DifferentiableOn ℂ (fun z ↦ bk.π z a) D := fun a ↦
    DifferentiableOn.fun_sum fun b _ ↦ hP a b
  have hM_diff : ∀ a b : Ω, DifferentiableOn ℂ (fun z ↦ bk.M z a b) D := fun a b ↦
    (hP a b).div ((hπ_diff a).mul (hπ_diff b)) fun z hz ↦ mul_ne_zero (hπ z hz a) (hπ z hz b)
  unfold normPartitionFnPairing normConfigWeightPairing
  refine DifferentiableOn.fun_sum fun τ _ ↦ ?_
  refine (differentiableOn_finset_prod Finset.univ fun v _ ↦ hπ_diff (τ v)).mul ?_
  refine differentiableOn_finset_prod (pairingEdges g) fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ x y => exact hM_diff (τ x.1) (τ y.1)

/-- Holomorphicity of `truncatedNormZ bk E g` on `D`. -/
theorem differentiableOn_truncatedNormZ {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω)
    {d n : ℕ} (E : Set (RegPairing d n)) (g : RegPairing d n) {D : Set ℂ}
    (hP : ∀ a b : Ω, DifferentiableOn ℂ (fun z ↦ bk.P z a b) D)
    (hπ : ∀ z ∈ D, ∀ a : Ω, bk.π z a ≠ 0) :
    DifferentiableOn ℂ (truncatedNormZ bk E g) D := by
  unfold truncatedNormZ
  split_ifs
  · exact differentiableOn_normPartitionFnPairing bk g hP hπ
  · exact differentiableOn_const 0

/-- Holomorphicity of `truncatedFirstMoment bk E` on `D`. -/
theorem differentiableOn_truncatedFirstMoment {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω)
    {d n : ℕ} (E : Set (RegPairing d n)) {D : Set ℂ}
    (hP : ∀ a b : Ω, DifferentiableOn ℂ (fun z ↦ bk.P z a b) D)
    (hπ : ∀ z ∈ D, ∀ a : Ω, bk.π z a ≠ 0) :
    DifferentiableOn ℂ (truncatedFirstMoment bk E) D := by
  let _ := instMeasurableSpaceRegPairing d n
  let _ := instDiscreteMeasurableSpaceRegPairing d n
  let P_all : Finset (RegPairing d n) := SimpleGraph.pairingFinset (RegHalfEdge d n)
  have hfun : truncatedFirstMoment bk E =
      fun z ↦ (((#P_all : ℝ)⁻¹ : ℝ) : ℂ) * ∑ g ∈ P_all, truncatedNormZ bk E g z := by
    funext z
    rw [truncatedFirstMoment, cmMeasure, SimpleGraph.configPairingMeasure_def,
      Finset.integral_uniformOn_finset, Complex.real_smul]
  rw [hfun]
  exact (differentiableOn_const _).mul
    (DifferentiableOn.fun_sum fun g _ ↦ differentiableOn_truncatedNormZ bk E g hP hπ)

private lemma betheKernel_pi_M_real_nonneg {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω) {t : ℝ}
    (hP : ∀ a b : Ω, (bk.P (t : ℂ) a b).im = 0 ∧ 0 ≤ (bk.P (t : ℂ) a b).re)
    (hπ : ∀ a : Ω, 0 < (bk.π (t : ℂ) a).re) :
    (∀ a : Ω, bk.π (t : ℂ) a = ((bk.π (t : ℂ) a).re : ℂ)) ∧
    (∀ a b : Ω, bk.M (t : ℂ) a b =
      (((bk.P (t : ℂ) a b).re / ((bk.π (t : ℂ) a).re * (bk.π (t : ℂ) b).re) : ℝ) : ℂ) ∧
      0 ≤ (bk.P (t : ℂ) a b).re / ((bk.π (t : ℂ) a).re * (bk.π (t : ℂ) b).re)) := by
  have hπ_im : ∀ a : Ω, (bk.π (t : ℂ) a).im = 0 := fun a ↦ by
    simp only [BetheKernel.π, Complex.im_sum]
    exact Finset.sum_eq_zero fun b _ ↦ (hP a b).1
  have hπ_eq : ∀ a : Ω, bk.π (t : ℂ) a = ((bk.π (t : ℂ) a).re : ℂ) := fun a ↦
    Complex.ext rfl (by rw [Complex.ofReal_im, hπ_im a])
  refine ⟨hπ_eq, fun a b ↦ ⟨?_, div_nonneg (hP a b).2 (mul_nonneg (hπ a).le (hπ b).le)⟩⟩
  have hP_eq : bk.P (t : ℂ) a b = ((bk.P (t : ℂ) a b).re : ℂ) :=
    Complex.ext rfl (by rw [Complex.ofReal_im, (hP a b).1])
  rw [BetheKernel.M, hP_eq, hπ_eq a, hπ_eq b]; push_cast; rfl

/-- Reality and nonnegativity of `normConfigWeightPairing` at real `t` when `P(t)` is real
nonnegative and `π(t)` is strictly positive. -/
theorem normConfigWeightPairing_real_nonneg_of_P_nonneg {Ω : Type*} [Fintype Ω]
    (bk : BetheKernel Ω) {d n : ℕ} (g : RegPairing d n) {t : ℝ}
    (hP : ∀ a b : Ω, (bk.P (t : ℂ) a b).im = 0 ∧ 0 ≤ (bk.P (t : ℂ) a b).re)
    (hπ : ∀ a : Ω, 0 < (bk.π (t : ℂ) a).re) (τ : Fin n → Ω) :
    (normConfigWeightPairing bk g (t : ℂ) τ).im = 0 ∧
      0 ≤ (normConfigWeightPairing bk g (t : ℂ) τ).re := by
  obtain ⟨hπ_eq, hM⟩ := betheKernel_pi_M_real_nonneg bk hP hπ
  let edgeVal : Sym2 (RegHalfEdge d n) → ℝ := Sym2.lift ⟨fun x y ↦
    (bk.P (t : ℂ) (τ x.1) (τ y.1)).re / ((bk.π (t : ℂ) (τ x.1)).re * (bk.π (t : ℂ) (τ y.1)).re),
    fun _ _ ↦ by dsimp only; rw [bk.P_symm, mul_comm]⟩
  have hEq : normConfigWeightPairing bk g (t : ℂ) τ =
      (((∏ v : Fin n, (bk.π (t : ℂ) (τ v)).re) * ∏ e ∈ pairingEdges g, edgeVal e : ℝ) : ℂ) := by
    unfold normConfigWeightPairing
    rw [Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_prod]
    congr 1
    · exact Finset.prod_congr rfl fun v _ ↦ hπ_eq (τ v)
    · refine Finset.prod_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with | _ x y => exact (hM (τ x.1) (τ y.1)).1
  rw [hEq, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, mul_nonneg (Finset.prod_nonneg fun v _ ↦ (hπ (τ v)).le)
    (Finset.prod_nonneg fun e _ ↦ ?_)⟩
  induction e using Sym2.ind with | _ x y => exact (hM (τ x.1) (τ y.1)).2

/-- Reality and nonnegativity of `normPartitionFnPairing` at real `t` when `P(t)` is real
nonnegative and `π(t)` is strictly positive. -/
theorem normPartitionFnPairing_real_nonneg_of_P_nonneg {Ω : Type*} [Fintype Ω]
    (bk : BetheKernel Ω) {d n : ℕ} (g : RegPairing d n) {t : ℝ}
    (hP : ∀ a b : Ω, (bk.P (t : ℂ) a b).im = 0 ∧ 0 ≤ (bk.P (t : ℂ) a b).re)
    (hπ : ∀ a : Ω, 0 < (bk.π (t : ℂ) a).re) :
    (normPartitionFnPairing bk g (t : ℂ)).im = 0 ∧
      0 ≤ (normPartitionFnPairing bk g (t : ℂ)).re := by
  unfold normPartitionFnPairing
  rw [Complex.im_sum, Complex.re_sum]
  exact ⟨Finset.sum_eq_zero fun τ _ ↦ (normConfigWeightPairing_real_nonneg_of_P_nonneg bk g hP hπ
      τ).1,
    Finset.sum_nonneg fun τ _ ↦ (normConfigWeightPairing_real_nonneg_of_P_nonneg bk g hP hπ τ).2⟩

/-- Reality and nonnegativity of `normConfigWeight` on any simple graph `G` when `P(t)` is real
nonnegative and `π(t)` is strictly positive. -/
theorem normConfigWeight_real_nonneg_of_P_nonneg {V Ω : Type*} [Fintype V] [Fintype Ω]
    (bk : BetheKernel Ω) (G : SimpleGraph V) {t : ℝ}
    (hP : ∀ a b : Ω, (bk.P (t : ℂ) a b).im = 0 ∧ 0 ≤ (bk.P (t : ℂ) a b).re)
    (hπ : ∀ a : Ω, 0 < (bk.π (t : ℂ) a).re) (σ : V → Ω) :
    (normConfigWeight bk G (t : ℂ) σ).im = 0 ∧
      0 ≤ (normConfigWeight bk G (t : ℂ) σ).re := by
  let := Classical.decRel G.Adj
  obtain ⟨hπ_eq, hM⟩ := betheKernel_pi_M_real_nonneg bk hP hπ
  let edgeVal : Sym2 V → ℝ := Sym2.lift ⟨fun u v ↦
    (bk.P (t : ℂ) (σ u) (σ v)).re / ((bk.π (t : ℂ) (σ u)).re * (bk.π (t : ℂ) (σ v)).re),
    fun _ _ ↦ by dsimp only; rw [bk.P_symm, mul_comm]⟩
  have hEq : normConfigWeight bk G (t : ℂ) σ =
      (((∏ v : V, (bk.π (t : ℂ) (σ v)).re) * ∏ e ∈ G.edgeFinset, edgeVal e : ℝ) : ℂ) := by
    unfold normConfigWeight
    rw [Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_prod]
    congr 1
    · exact Finset.prod_congr rfl fun v _ ↦ hπ_eq (σ v)
    · refine Finset.prod_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with | _ u v => exact (hM (σ u) (σ v)).1
  rw [hEq, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, mul_nonneg (Finset.prod_nonneg fun v _ ↦ (hπ (σ v)).le)
    (Finset.prod_nonneg fun e _ ↦ ?_)⟩
  induction e using Sym2.ind with | _ u v => exact (hM (σ u) (σ v)).2

/-- **Interface packaging Lemma 4.21 (`lem:graph-truncation`) + Lemma 5.5** for a `BetheKernel`
at a real parameter `t` and regular degree `d ≥ 3`: supplies the open disk `D₁ = ball (t : ℂ) r₁`,
an open real neighborhood `I` around `t`, good-pairing events `E_n`, nonvanishing holomorphic
first-moment limit `a`, real-line mixed cycle factorial-moment ratios `(B2)` on `I`, `(B3)` on
`D₁`, real-line second-moment upper bound `(B4)` on `I`, locally uniform complex second-moment
bound `(B5)` on `D₁`, and nonvanishing `1 + δ_ℓ(z) ≠ 0` (`ℓ ≥ 3`) on `D₁`. -/
structure TruncatedRSSCData {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (bk : BetheKernel Ω) (d : ℕ) (t : ℝ) where
  /-- Radius `r₁ > 0` of the open complex disk `D₁ = Metric.ball (t : ℂ) r₁`. -/
  r₁ : ℝ
  /-- Positivity of the disk radius. -/
  hr₁ : 0 < r₁
  /-- Open real neighborhood `I` of `t`. -/
  I : Set ℝ
  /-- Openness of `I`. -/
  hI_open : IsOpen I
  /-- `t` belongs to `I`. -/
  ht_mem : t ∈ I
  /-- Holomorphicity of the edge kernel `P` on `D₁`. -/
  hP_diff : ∀ a b : Ω, DifferentiableOn ℂ (fun z ↦ bk.P z a b) (Metric.ball (t : ℂ) r₁)
  /-- Nonvanishing of vertex marginals `π` on `D₁`. -/
  hπ_ne : ∀ z ∈ Metric.ball (t : ℂ) r₁, ∀ a : Ω, bk.π z a ≠ 0
  /-- Reality and nonnegativity of `normPartitionFnPairing` on the real interval `I`. -/
  hZ_real : ∀ s ∈ I, ∀ n (g : RegPairing d n),
    (normPartitionFnPairing bk g (s : ℂ)).im = 0 ∧
    0 ≤ (normPartitionFnPairing bk g (s : ℂ)).re
  /-- Good-pairing truncation events `E_n`. -/
  E : ∀ n, Set (RegPairing d n)
  /-- Nonvanishing holomorphic first-moment limit `a` on `D₁`. -/
  a : ℂ → ℂ
  /-- Holomorphicity of `a` on `D₁`. -/
  ha_diff : DifferentiableOn ℂ a (Metric.ball (t : ℂ) r₁)
  /-- Nonvanishing of `a` on `D₁`. -/
  ha_ne : ∀ z ∈ Metric.ball (t : ℂ) r₁, a z ≠ 0
  /-- Locally uniform convergence `A_n → a` on compact subsets of `D₁`. -/
  hA_tendsto : ∀ K ⊆ Metric.ball (t : ℂ) r₁, IsCompact K →
    ∀ ε > 0, ∀ᶠ n in admissibleFilter d, ∀ z ∈ K,
      ‖truncatedFirstMoment bk (E n) z - a z‖ < ε
  /-- Real-line mixed cycle factorial-moment ratios `(B2)` on `I`. -/
  hB2 : ∀ s ∈ I, ∀ (m : ℕ) (j : Fin m → ℕ),
    Tendsto (fun n ↦
      (∫ g, truncatedNormZ bk (E n) g (s : ℂ) *
        (∏ i : Fin m, ((shortCycleCount d n (i.1 + 1) g).descFactorial (j i) : ℝ) : ℂ)
        ∂cmMeasure d n) / truncatedFirstMoment bk (E n) (s : ℂ))
      (admissibleFilter d)
      (𝓝 (∏ i : Fin m,
        ((cyclePoissonMean d (i.1 + 1) : ℂ) *
          (1 + cycleFactorDelta bk (i.1 + 1) (s : ℂ))) ^ j i))
  /-- Square-summability `(B3)` on compact subsets of `D₁`. -/
  hB3 : ∀ K ⊆ Metric.ball (t : ℂ) r₁, IsCompact K →
    Summable (fun ℓ ↦
      cyclePoissonMean d ℓ * compactSupNorm K (cycleFactorDelta bk ℓ) ^ 2)
  /-- Real-line second-moment upper bound `(B4)` on `I`. -/
  hB4 : ∀ s ∈ I, ∀ ε > 0, ∀ᶠ n in admissibleFilter d,
    (∫ g, ‖truncatedNormZ bk (E n) g (s : ℂ)‖ ^ 2 ∂cmMeasure d n) /
      ‖truncatedFirstMoment bk (E n) (s : ℂ)‖ ^ 2 ≤
      Real.exp (∑' k : ℕ,
        cyclePoissonMean d (k + 1) * ‖cycleFactorDelta bk (k + 1) (s : ℂ)‖ ^ 2) + ε
  /-- Locally uniform complex second-moment bound `(B5)` on compact subsets of `D₁`. -/
  hB5 : ∀ K ⊆ Metric.ball (t : ℂ) r₁, IsCompact K →
    ∃ C : ℝ, ∀ᶠ n in admissibleFilter d, ∀ z ∈ K,
      ∫ g, ‖truncatedNormZ bk (E n) g z‖ ^ 2 ∂cmMeasure d n ≤
        C * ‖truncatedFirstMoment bk (E n) z‖ ^ 2
  /-- Nonvanishing `1 + δ_ℓ(z) ≠ 0` for `ℓ ≥ 3` on `D₁`. -/
  hdelta_ne : ∀ ℓ ≥ 3, ∀ z ∈ Metric.ball (t : ℂ) r₁, 1 + cycleFactorDelta bk ℓ z ≠ 0

/-- **Section 5.3 Assembly (Theorem 5.1 from `TruncatedRSSCData`)**: for any `BetheKernel` at
real `t` and regular degree `d ≥ 3`, `TruncatedRSSCData bk d t` implies that `canonicalPartitionFn`
is zero-free on `Metric.closedBall (t : ℂ) (data.r₁ / 4)` with probability `→ 1` under
`rrgMeasure d n` along `admissibleFilter d`. -/
theorem pointwise_zero_free_of_truncated_rssc {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {bk : BetheKernel Ω} {d : ℕ} (hd : 3 ≤ d) {t : ℝ} (data : TruncatedRSSCData bk d t) :
    Tendsto (fun n ↦ (rrgMeasure d n).real
      {G : SimpleGraph (Fin n) |
        ∀ z ∈ Metric.closedBall (t : ℂ) (data.r₁ / 4), canonicalPartitionFn bk G z ≠ 0})
      (admissibleFilter d) (𝓝 1) := by
  classical
  let D₁ : Set ℂ := Metric.ball (t : ℂ) data.r₁
  let r₂ : ℝ := data.r₁ / 2
  have hr₂ : 0 < r₂ := half_pos data.hr₁
  let D₂ : Opens ℂ := ⟨Metric.ball (t : ℂ) r₂, Metric.isOpen_ball⟩
  have hD₂_sub : (D₂ : Set ℂ) ⊆ D₁ :=
    Metric.ball_subset_ball (by dsimp only [r₂]; linarith [data.hr₁])
  let K₁ : Set ℂ := Metric.closedBall (t : ℂ) r₂
  have hK₁_comp : IsCompact K₁ := isCompact_closedBall _ _
  have hK₁_ne : K₁.Nonempty := ⟨(t : ℂ), Metric.mem_closedBall_self hr₂.le⟩
  have hK₁_sub : K₁ ⊆ D₁ := Metric.closedBall_subset_ball (by dsimp only [r₂]; linarith [data.hr₁])
  -- Step 1: Uniform lower bound on `‖a z‖` over `K₁` gives `(B0)`: `A_n ≠ 0` on `D₂` eventually.
  have hcont_a : ContinuousOn (fun z ↦ ‖data.a z‖) K₁ :=
    (data.ha_diff.mono hK₁_sub).continuousOn.norm
  obtain ⟨z_min, hz_min, hmin⟩ := hK₁_comp.exists_isMinOn hK₁_ne hcont_a
  let m₀ : ℝ := ‖data.a z_min‖
  have hm₀ : 0 < m₀ := norm_pos_iff.mpr (data.ha_ne z_min (hK₁_sub hz_min))
  have hA_ne_ev : ∀ᶠ n in admissibleFilter d,
      ∀ z ∈ (D₂ : Set ℂ), truncatedFirstMoment bk (data.E n) z ≠ 0 := by
    filter_upwards [data.hA_tendsto K₁ hK₁_sub hK₁_comp (m₀ / 2) (half_pos hm₀)] with n hn z hz
    have hzK₁ : z ∈ K₁ := Metric.ball_subset_closedBall hz
    have hdiff : ‖truncatedFirstMoment bk (data.E n) z - data.a z‖ < m₀ / 2 := hn z hzK₁
    have hge : m₀ ≤ ‖data.a z‖ := hmin hzK₁
    have htri : ‖data.a z‖ - ‖truncatedFirstMoment bk (data.E n) z - data.a z‖ ≤
        ‖truncatedFirstMoment bk (data.E n) z‖ := by
      have := norm_sub_norm_le (data.a z) (data.a z - truncatedFirstMoment bk (data.E n) z)
      simpa [sub_sub_cancel, norm_sub_rev] using this
    exact norm_pos_iff.mp (by linarith)
  -- Step 2: Set up the sequence along `admissibleSeq d` for Theorem 3.2.
  let nseq : ℕ → ℕ := admissibleSeq d
  have hnseq_adm : ∀ k, AdmissibleN d (nseq k) := admissibleSeq_admissible hd
  have hnseq_tend : Tendsto nseq atTop (admissibleFilter d) := admissibleSeq_tendsto hd
  let _ : ∀ k, MeasurableSpace (RegPairing d (nseq k)) := fun k ↦ instMeasurableSpaceRegPairing d _
  let _ : ∀ k, DiscreteMeasurableSpace (RegPairing d (nseq k)) :=
    fun k ↦ instDiscreteMeasurableSpaceRegPairing d (nseq k)
  let _ : ∀ k, IsProbabilityMeasure (cmMeasure d (nseq k)) :=
    fun k ↦ isProbabilityMeasure_cmMeasure (hnseq_adm k)
  have hP_diff₂ : ∀ a b : Ω, DifferentiableOn ℂ (fun z ↦ bk.P z a b) (D₂ : Set ℂ) := fun a b ↦
    (data.hP_diff a b).mono hD₂_sub
  have hπ_ne₂ : ∀ z ∈ (D₂ : Set ℂ), ∀ a : Ω, bk.π z a ≠ 0 := fun z hz a ↦
    data.hπ_ne z (hD₂_sub hz) a
  let F : ∀ k, RegPairing d (nseq k) → HoloSpace D₂ := fun k g ↦
    if h : ∀ z ∈ (D₂ : Set ℂ), truncatedFirstMoment bk (data.E (nseq k)) z ≠ 0 then
      TauCeti.HolomorphicFunctions.of D₂
        (fun z ↦ truncatedNormZ bk (data.E (nseq k)) g z /
          truncatedFirstMoment bk (data.E (nseq k)) z)
        ((differentiableOn_truncatedNormZ bk (data.E (nseq k)) g hP_diff₂ hπ_ne₂).div
          (differentiableOn_truncatedFirstMoment bk (data.E (nseq k)) hP_diff₂ hπ_ne₂) h)
    else TauCeti.HolomorphicFunctions.of D₂ (fun _ ↦ 0) (differentiableOn_const 0)
  have hA_ne_seq : ∀ᶠ k in atTop,
      ∀ z ∈ (D₂ : Set ℂ), truncatedFirstMoment bk (data.E (nseq k)) z ≠ 0 :=
    hnseq_tend.eventually hA_ne_ev
  have hF_ext : ∀ᶠ k in atTop, ∀ g z, z ∈ (D₂ : Set ℂ) →
      extend (F k g) z =
        truncatedNormZ bk (data.E (nseq k)) g z / truncatedFirstMoment bk (data.E (nseq k)) z := by
    filter_upwards [hA_ne_seq] with k hk g z hz
    dsimp only [F]
    split_ifs
    exact (extend_apply _ ⟨z, hz⟩).trans (TauCeti.HolomorphicFunctions.of_apply _ _ ⟨z, hz⟩)
  -- Step 3: Restrict `I` to `I' = I ∩ D₂` and verify all hypotheses of Theorem 3.2.
  let I' : Set ℝ := data.I ∩ {s : ℝ | (s : ℂ) ∈ (D₂ : Set ℂ)}
  have hI'_open : IsOpen I' :=
    data.hI_open.inter (Metric.isOpen_ball.preimage Complex.continuous_ofReal)
  have hI'_ne : I'.Nonempty := ⟨t, data.ht_mem, Metric.mem_ball_self hr₂⟩
  have hI'_sub : ∀ s ∈ I', (s : ℂ) ∈ (D₂ : Set ℂ) := fun _ hs ↦ hs.2
  have hD₂_conn : IsPreconnected (D₂ : Set ℂ) := (convex_ball (t : ℂ) r₂).isPreconnected
  have hlam_pos : ∀ ℓ ≥ 1, 0 < cyclePoissonMean d ℓ := fun _ hℓ ↦
    cyclePoissonMean_pos (by omega) hℓ
  have hδ_diff : ∀ ℓ ≥ 1, DifferentiableOn ℂ (cycleFactorDelta bk ℓ) (D₂ : Set ℂ) := fun ℓ _ ↦
    differentiableOn_cycleFactorDelta bk hP_diff₂ hπ_ne₂ ℓ
  have hF_real : ∀ s ∈ I', ∀ᶠ k in atTop, ∀ᵐ g ∂cmMeasure d (nseq k),
      (extend (F k g) (s : ℂ)).im = 0 ∧ 0 ≤ (extend (F k g) (s : ℂ)).re := by
    intro s hs
    filter_upwards [hA_ne_seq, hF_ext] with k hk hfk
    refine ae_of_all _ fun g ↦ ?_
    rw [hfk g (s : ℂ) hs.2]
    have hY_real : ∀ g' : RegPairing d (nseq k),
        (truncatedNormZ bk (data.E (nseq k)) g' (s : ℂ)).im = 0 ∧
        0 ≤ (truncatedNormZ bk (data.E (nseq k)) g' (s : ℂ)).re := fun g' ↦ by
      unfold truncatedNormZ
      split_ifs
      · exact data.hZ_real s hs.1 (nseq k) g'
      · simp
    let P_all : Finset (RegPairing d (nseq k)) := SimpleGraph.pairingFinset (RegHalfEdge d (nseq k))
    have hA_eq : truncatedFirstMoment bk (data.E (nseq k)) (s : ℂ) =
        (((#P_all : ℝ)⁻¹ : ℝ) : ℂ) *
          ∑ g' ∈ P_all, truncatedNormZ bk (data.E (nseq k)) g' (s : ℂ) := by
      rw [truncatedFirstMoment, cmMeasure, SimpleGraph.configPairingMeasure_def,
        Finset.integral_uniformOn_finset, Complex.real_smul]
    have hA_im : (truncatedFirstMoment bk (data.E (nseq k)) (s : ℂ)).im = 0 := by
      rw [hA_eq, Complex.im_ofReal_mul, Complex.im_sum,
        Finset.sum_eq_zero fun g' _ ↦ (hY_real g').1, mul_zero]
    have hA_nn : 0 ≤ (truncatedFirstMoment bk (data.E (nseq k)) (s : ℂ)).re := by
      rw [hA_eq, Complex.re_ofReal_mul, Complex.re_sum]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun g' _ ↦ (hY_real g').2)
    have hA_pos : 0 < (truncatedFirstMoment bk (data.E (nseq k)) (s : ℂ)).re := by
      rcases hA_nn.eq_or_lt with h0 | hpos
      · exact (hk (s : ℂ) hs.2 (Complex.ext h0.symm hA_im)).elim
      · exact hpos
    have hY_c : truncatedNormZ bk (data.E (nseq k)) g (s : ℂ) =
        ((truncatedNormZ bk (data.E (nseq k)) g (s : ℂ)).re : ℂ) :=
      Complex.ext rfl (by rw [Complex.ofReal_im, (hY_real g).1])
    have hA_c : truncatedFirstMoment bk (data.E (nseq k)) (s : ℂ) =
        ((truncatedFirstMoment bk (data.E (nseq k)) (s : ℂ)).re : ℂ) :=
      Complex.ext rfl (by rw [Complex.ofReal_im, hA_im])
    rw [hY_c, hA_c, ← Complex.ofReal_div, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, div_nonneg (hY_real g).2 hA_pos.le⟩
  have hB1 : ∀ (m : ℕ) (c : Fin m → ℕ),
      Tendsto (fun k ↦ (cmMeasure d (nseq k)).real
        {g | ∀ i : Fin m, shortCycleCount d (nseq k) (i.1 + 1) g = c i})
        atTop (𝓝 (poissonPointProb (cyclePoissonMean d) m c)) :=
    cm_shortCycles_tendsto_poisson_comp (by omega)
      (hnseq_tend.mono_right (admissibleFilter_le_evenProdFilter d))
  have hB2 : ∀ s ∈ I', ∀ (m : ℕ) (j : Fin m → ℕ),
      (∀ᶠ k in atTop, Integrable (fun g ↦
        extend (F k g) (s : ℂ) *
          (∏ i : Fin m, ((shortCycleCount d (nseq k) (i.1 + 1) g).descFactorial (j i) : ℝ) : ℂ))
        (cmMeasure d (nseq k))) ∧
      Tendsto (fun k ↦ ∫ g,
        extend (F k g) (s : ℂ) *
          (∏ i : Fin m, ((shortCycleCount d (nseq k) (i.1 + 1) g).descFactorial (j i) : ℝ) : ℂ)
        ∂cmMeasure d (nseq k))
        atTop (𝓝 (∏ i : Fin m,
          ((cyclePoissonMean d (i.1 + 1) : ℂ) *
            (1 + cycleFactorDelta bk (i.1 + 1) (s : ℂ))) ^ j i)) := by
    intro s hs m j
    refine ⟨Eventually.of_forall fun _ ↦ Integrable.of_finite, ?_⟩
    refine ((data.hB2 s hs.1 m j).comp hnseq_tend).congr' ?_
    filter_upwards [hF_ext] with k hfk
    dsimp only [Function.comp_apply]
    rw [← integral_div]
    refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
    dsimp only
    rw [hfk g (s : ℂ) hs.2, div_mul_eq_mul_div]
  have hB3 : ∀ K ⊆ (D₂ : Set ℂ), IsCompact K →
      Summable (fun ℓ ↦ cyclePoissonMean d ℓ * compactSupNorm K (cycleFactorDelta bk ℓ) ^ 2) :=
    fun K hK hKc ↦ data.hB3 K (hK.trans hD₂_sub) hKc
  have hB4 : ∀ s ∈ I',
      (∀ᶠ k in atTop, Integrable (fun g ↦ ‖extend (F k g) (s : ℂ)‖ ^ 2)
        (cmMeasure d (nseq k))) ∧
      ∀ ε > 0, ∀ᶠ k in atTop,
        ∫ g, ‖extend (F k g) (s : ℂ)‖ ^ 2 ∂cmMeasure d (nseq k) ≤
          Real.exp (∑' j : ℕ,
            cyclePoissonMean d (j + 1) * ‖cycleFactorDelta bk (j + 1) (s : ℂ)‖ ^ 2) + ε := by
    intro s hs
    refine ⟨Eventually.of_forall fun _ ↦ Integrable.of_finite, fun ε hε ↦ ?_⟩
    filter_upwards [hnseq_tend.eventually (data.hB4 s hs.1 ε hε), hF_ext] with k hk hfk
    have hEq : (∫ g, ‖extend (F k g) (s : ℂ)‖ ^ 2 ∂cmMeasure d (nseq k)) =
        (∫ g, ‖truncatedNormZ bk (data.E (nseq k)) g (s : ℂ)‖ ^ 2 ∂cmMeasure d (nseq k)) /
          ‖truncatedFirstMoment bk (data.E (nseq k)) (s : ℂ)‖ ^ 2 := by
      rw [← integral_div]
      refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
      dsimp only
      rw [hfk g (s : ℂ) hs.2, norm_div, div_pow]
    rw [hEq]
    exact hk
  have hB5 : ∀ K ⊆ (D₂ : Set ℂ), IsCompact K → ∃ C : ℝ, ∀ᶠ k in atTop, ∀ z ∈ K,
      Integrable (fun g ↦ ‖extend (F k g) z‖ ^ 2) (cmMeasure d (nseq k)) ∧
      ∫ g, ‖extend (F k g) z‖ ^ 2 ∂cmMeasure d (nseq k) ≤ C := by
    intro K hKD hKc
    obtain ⟨C, hC⟩ := data.hB5 K (hKD.trans hD₂_sub) hKc
    refine ⟨C, ?_⟩
    filter_upwards [hnseq_tend.eventually hC, hA_ne_seq, hF_ext] with k hk hAne hfk z hz
    refine ⟨Integrable.of_finite, ?_⟩
    have hzD₂ : z ∈ (D₂ : Set ℂ) := hKD hz
    have hEq : (∫ g, ‖extend (F k g) z‖ ^ 2 ∂cmMeasure d (nseq k)) =
        (∫ g, ‖truncatedNormZ bk (data.E (nseq k)) g z‖ ^ 2 ∂cmMeasure d (nseq k)) /
          ‖truncatedFirstMoment bk (data.E (nseq k)) z‖ ^ 2 := by
      rw [← integral_div]
      refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
      dsimp only
      rw [hfk g z hzD₂, norm_div, div_pow]
    rw [hEq, div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr (hAne z hzD₂)))]
    exact hk z hz
  have hnz : ∀ ℓ ≥ 3, ∀ z ∈ (D₂ : Set ℂ), 1 + cycleFactorDelta bk ℓ z ≠ 0 :=
    fun ℓ hℓ z hz ↦ data.hdelta_ne ℓ hℓ z (hD₂_sub hz)
  -- Step 4: Apply Theorem 3.2 on `K₀ = closedBall t (r₁ / 4) ⊆ D₂` and transfer to `rrgMeasure`.
  let K₀ : Set ℂ := Metric.closedBall (t : ℂ) (data.r₁ / 4)
  have hK₀_sub : K₀ ⊆ (D₂ : Set ℂ) :=
    Metric.closedBall_subset_ball (by dsimp only [r₂]; linarith [data.hr₁])
  have hK₀_comp : IsCompact K₀ := isCompact_closedBall _ _
  have hzf := (reinforced_small_subgraph_conditioning_zero_free
    (Ω := fun k ↦ RegPairing d (nseq k)) (μ := fun k ↦ cmMeasure d (nseq k))
    (D := D₂) hD₂_conn hI'_open hI'_ne hI'_sub
    (F := F) (X := fun k ℓ g ↦ shortCycleCount d (nseq k) ℓ g)
    (lam := cyclePoissonMean d) (δ := cycleFactorDelta bk)
    hlam_pos hδ_diff (Eventually.of_forall fun _ ↦ measurable_of_countable _)
    (Eventually.of_forall fun _ _ _ ↦ measurable_of_countable _)
    hF_real hB1 hB2 hB3 hB4 hB5 hnz hK₀_sub hK₀_comp).1
  rw [tendsto_admissibleFilter_iff_comp_admissibleSeq hd]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hzf tendsto_const_nhds ?_ ?_
  · filter_upwards [hF_ext] with k hfk
    rw [rrgMeasure_real_eq_cmMeasure_shortCycles_div]
    refine div_le_div_of_nonneg_right (measureReal_mono ?_) measureReal_nonneg
    intro g ⟨hF_nz, h1, h2⟩
    refine ⟨fun z hz ↦ ?_, h1, h2⟩
    have hsimp : SimpleGraph.IsSimplePairing g :=
      (shortCycleCount_one_two_eq_zero_iff_isSimplePairing g).mp ⟨h1, h2⟩
    have hFz_ne : truncatedNormZ bk (data.E (nseq k)) g z /
        truncatedFirstMoment bk (data.E (nseq k)) z ≠ 0 := by
      rw [← hfk g z (hK₀_sub hz)]
      exact hF_nz z hz
    have hYz_ne : truncatedNormZ bk (data.E (nseq k)) g z ≠ 0 := fun h0 ↦
      hFz_ne (by rw [h0, zero_div])
    have hgE : g ∈ data.E (nseq k) := by
      by_contra hnot
      simp [truncatedNormZ, hnot] at hYz_ne
    have hnorm_ne : normPartitionFnPairing bk g z ≠ 0 := by
      simpa [truncatedNormZ, hgE] using hYz_ne
    rw [normPartitionFnPairing_eq_of_isSimplePairing bk hsimp z] at hnorm_ne
    exact mul_ne_zero (pow_ne_zero _ (Complex.exp_ne_zero _)) hnorm_ne
  · filter_upwards [hnseq_tend.eventually (eventually_isProbabilityMeasure_rrgMeasure hd)] with k _
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- **Hardcore specialization of Section 5.3 (Theorem 5.1)**: for `d ≥ 3` and `α ∈ (0, 1/2)`,
`TruncatedRSSCData (hardcoreKernel d) d α` yields `r > 0` such that `hardcoreZ d G` is zero-free on
`Metric.closedBall (α : ℂ) r` with probability `→ 1` under `rrgMeasure d n`. -/
theorem hardcore_pointwise_zero_free_of_truncated_rssc {d : ℕ} (hd : 3 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 1 / 2) (data : TruncatedRSSCData (hardcoreKernel d) d α) :
    ∃ r > 0, Tendsto (fun n ↦ (rrgMeasure d n).real
      {G : SimpleGraph (Fin n) |
        ∀ z ∈ Metric.closedBall (α : ℂ) r, hardcoreZ d G z ≠ 0})
      (admissibleFilter d) (𝓝 1) := by
  let r : ℝ := min (data.r₁ / 4) (min (α / 2) ((1 / 2 - α) / 2))
  have hr : 0 < r := lt_min (by linarith [data.hr₁]) (lt_min (half_pos hα0) (by linarith))
  have hr_le : r ≤ data.r₁ / 4 := min_le_left _ _
  have hr_α : r ≤ α / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr_half : r ≤ (1 / 2 - α) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hcan := pointwise_zero_free_of_truncated_rssc hd data
  have hinter := tendsto_rrg_biInter_of_finset hd ({true, false} : Finset Bool)
    (A := fun b n ↦ if b then SimpleGraph.prescribedDegreeSet (fun _ : Fin n ↦ d)
      else {G : SimpleGraph (Fin n) |
        ∀ z ∈ Metric.closedBall (α : ℂ) (data.r₁ / 4),
          canonicalPartitionFn (hardcoreKernel d) G z ≠ 0})
    (fun b _ ↦ by
      cases b
      · simpa using hcan
      · simpa using tendsto_rrg_prescribedDegreeSet' hd)
  refine ⟨r, hr, tendsto_rrg_of_subset hd (fun n G hG z hz ↦ ?_) hinter⟩
  simp only [Set.mem_iInter, Finset.mem_insert, Finset.mem_singleton] at hG
  have hGdeg : G ∈ SimpleGraph.prescribedDegreeSet (fun _ : Fin n ↦ d) :=
    by simpa using hG true (Or.inl rfl)
  have hGzf : ∀ w ∈ Metric.closedBall (α : ℂ) (data.r₁ / 4),
      canonicalPartitionFn (hardcoreKernel d) G w ≠ 0 :=
    by simpa using hG false (Or.inr rfl)
  have hdist : ‖z - (α : ℂ)‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have habs : |z.re - α| ≤ r := by
    have h1 : |z.re - α| ≤ ‖z - (α : ℂ)‖ := by simpa using Complex.abs_re_le_norm (z - (α : ℂ))
    exact h1.trans hdist
  have hre_lo : 0 < z.re := by linarith [(abs_le.mp habs).1]
  have hre_hi : z.re < 1 / 2 := by linarith [(abs_le.mp habs).2]
  have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hre_lo; linarith
  have h1z : 1 - z ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0; simp at this; linarith
  have h2z : 1 - 2 * z ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0; simp at this; linarith
  rw [hardcoreZ_eq_canonical (by omega) hGdeg hz0 h1z h2z]
  exact hGzf z (Metric.closedBall_subset_closedBall hr_le hz)

/-- **Potts & proper-coloring specialization of Section 5.3 (Theorem 5.1)**: for `d ≥ 3`, `q ≥ 2`,
and `β ∈ [0, 1)`, `TruncatedRSSCData (pottsKernel d q) d β` yields `r > 0` such that
`pottsPartitionFn G q` is zero-free on `Metric.closedBall (β : ℂ) r` with probability `→ 1` under
`rrgMeasure d n`. -/
theorem potts_pointwise_zero_free_of_truncated_rssc {d q : ℕ} (hd : 3 ≤ d) (hq : 2 ≤ q) {β : ℝ}
    (hβ0 : 0 ≤ β) (data : TruncatedRSSCData (pottsKernel d q) d β) :
    ∃ r > 0, Tendsto (fun n ↦ (rrgMeasure d n).real
      {G : SimpleGraph (Fin n) |
        ∀ z ∈ Metric.closedBall (β : ℂ) r, pottsPartitionFn G q z ≠ 0})
      (admissibleFilter d) (𝓝 1) := by
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq
  let r : ℝ := min (data.r₁ / 4) (((q : ℝ) - 1 + β) / 2)
  have hr : 0 < r := lt_min (by linarith [data.hr₁]) (by linarith)
  have hr_le : r ≤ data.r₁ / 4 := min_le_left _ _
  have hr_den : r ≤ ((q : ℝ) - 1 + β) / 2 := min_le_right _ _
  have hcan := pointwise_zero_free_of_truncated_rssc hd data
  have hinter := tendsto_rrg_biInter_of_finset hd ({true, false} : Finset Bool)
    (A := fun b n ↦ if b then SimpleGraph.prescribedDegreeSet (fun _ : Fin n ↦ d)
      else {G : SimpleGraph (Fin n) |
        ∀ z ∈ Metric.closedBall (β : ℂ) (data.r₁ / 4),
          canonicalPartitionFn (pottsKernel d q) G z ≠ 0})
    (fun b _ ↦ by
      cases b
      · simpa using hcan
      · simpa using tendsto_rrg_prescribedDegreeSet' hd)
  refine ⟨r, hr, tendsto_rrg_of_subset hd (fun n G hG z hz ↦ ?_) hinter⟩
  simp only [Set.mem_iInter, Finset.mem_insert, Finset.mem_singleton] at hG
  have hGdeg : G ∈ SimpleGraph.prescribedDegreeSet (fun _ : Fin n ↦ d) :=
    by simpa using hG true (Or.inl rfl)
  have hGzf : ∀ w ∈ Metric.closedBall (β : ℂ) (data.r₁ / 4),
      canonicalPartitionFn (pottsKernel d q) G w ≠ 0 :=
    by simpa using hG false (Or.inr rfl)
  have hdist : ‖z - (β : ℂ)‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have habs : |z.re - β| ≤ r := by
    have h1 : |z.re - β| ≤ ‖z - (β : ℂ)‖ := by simpa using Complex.abs_re_le_norm (z - (β : ℂ))
    exact h1.trans hdist
  have hden : (q : ℂ) - 1 + z ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0; simp at this; linarith [(abs_le.mp habs).1]
  rw [pottsPartitionFn_eq_canonical (by omega) hGdeg hden]
  exact hGzf z (Metric.closedBall_subset_closedBall hr_le hz)

end TruncatedRSSC

/-! ### 3. Section 4.4 / Lemma 4.26 Janson-SSC Assembly (Colorability & Geometric RS) -/

section ColoringJansonSSC

open scoped Classical in
/-- Real-valued truncated normalized partition function `Y_n(g) = Re(𝒵_g(t)) · 1_{E_n}(g)`. -/
@[expose] noncomputable def truncatedRealZ {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω)
    {d n : ℕ} (E : Set (RegPairing d n)) (g : RegPairing d n) (t : ℝ) : ℝ :=
  if g ∈ E then (normPartitionFnPairing bk g (t : ℂ)).re else 0

/-- Unnormalized two-replica weight of spin pairs `(σ, τ)` whose empirical overlap deviates from
`R` by at least `ε` in `ℓ_∞` norm: `𝒵_g(t)² · μ_g^{⊗ 2}(‖ρ(σ, τ) - R‖_∞ ≥ ε)`. -/
@[expose] noncomputable def badOverlapPairSum {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (bk : BetheKernel Ω) {d n : ℕ} (t : ℝ) (R : Ω → Ω → ℝ) (ε : ℝ)
    (g : RegPairing d n) : ℝ :=
  ∑ σ : Fin n → Ω, ∑ τ : Fin n → Ω,
    if ∃ a b : Ω, ε ≤ |empiricalOverlap σ τ a b - R a b| then
      (normConfigWeightPairing bk g (t : ℂ) σ).re *
        (normConfigWeightPairing bk g (t : ℂ) τ).re
    else 0

/-- Real-line truncation and overlap-error data for Janson's small subgraph conditioning
(Theorem 3.6 + Lemma 4.21 at a single real parameter `t`, overlap target `R`, and tolerance `ε`). -/
structure TruncatedRealSSCData {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (bk : BetheKernel Ω) (d : ℕ) (t : ℝ) (R : Ω → Ω → ℝ) (ε : ℝ) where
  /-- Good-pairing truncation events `E_n`. -/
  E : ∀ n, Set (RegPairing d n)
  /-- Eventual positivity of the truncated first moment `A_n = 𝔼_{CM_{n,d}}[Y_n]`. -/
  hA_pos : ∀ᶠ n in admissibleFilter d,
    0 < ∫ g, truncatedRealZ bk (E n) g t ∂cmMeasure d n
  /-- Mixed cycle factorial-moment ratio convergence `(B2)` on the real line. -/
  hB2 : ∀ (m : ℕ) (j : Fin m → ℕ),
    Tendsto (fun n ↦
      (∫ g, truncatedRealZ bk (E n) g t *
        ∏ i : Fin m, ((shortCycleCount d n (i.1 + 1) g).descFactorial (j i) : ℝ)
        ∂cmMeasure d n) /
      (∫ g, truncatedRealZ bk (E n) g t ∂cmMeasure d n))
      (admissibleFilter d)
      (𝓝 (∏ i : Fin m,
        (cyclePoissonMean d (i.1 + 1) *
          (1 + (cycleFactorDelta bk (i.1 + 1) (t : ℂ)).re)) ^ j i))
  /-- Square-summability `∑_{ℓ ≥ 1} λ_ℓ (Re δ_ℓ(t))² < ∞`. -/
  hsum : Summable (fun k : ℕ ↦
    cyclePoissonMean d (k + 1) * (cycleFactorDelta bk (k + 1) (t : ℂ)).re ^ 2)
  /-- Second-moment upper bound `(B4)` on the real line. -/
  hB4 : ∀ η > 0, ∀ᶠ n in admissibleFilter d,
    (∫ g, (truncatedRealZ bk (E n) g t) ^ 2 ∂cmMeasure d n) /
      (∫ g, truncatedRealZ bk (E n) g t ∂cmMeasure d n) ^ 2 ≤
      Real.exp (∑' k : ℕ,
        cyclePoissonMean d (k + 1) * (cycleFactorDelta bk (k + 1) (t : ℂ)).re ^ 2) + η
  /-- Nonvanishing `1 + Re δ_ℓ(t) ≠ 0` for `ℓ ≥ 3`. -/
  hdelta_ne : ∀ ℓ ≥ 3, 1 + (cycleFactorDelta bk ℓ (t : ℂ)).re ≠ 0
  /-- Overlap-error decay `𝔼_{CM}[badOverlapPairSum · 1_{E_n}] / A_n² → 0`. -/
  hoverlap : Tendsto (fun n ↦
    (∫ g, (open scoped Classical in if g ∈ E n then badOverlapPairSum bk t R ε g else 0)
      ∂cmMeasure d n) /
      (∫ g, truncatedRealZ bk (E n) g t ∂cmMeasure d n) ^ 2)
    (admissibleFilter d) (𝓝 0)

/-- **General Janson-SSC positivity & overlap concentration** at a real parameter `t` with
nonnegative real configuration weights: from `TruncatedRealSSCData bk d t R ε`, both
(a) `(normPartitionFn bk G t).re > 0` holds `whp` under `rrgMeasure d n`, and
(b) `𝔼_{G ∼ 𝒢_{n,d}}[μ_G^{⊗ 2}(‖ρ(σ, τ) - R‖_∞ ≥ ε)] → 0` along `admissibleFilter d`. -/
theorem pos_and_overlap_concentration_of_truncated_ssc {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [Nonempty Ω] {bk : BetheKernel Ω} {d : ℕ} (hd : 3 ≤ d) {t : ℝ} {R : Ω → Ω → ℝ} {ε : ℝ}
    (hw_graph : ∀ n (G : SimpleGraph (Fin n)) (σ : Fin n → Ω),
      0 ≤ (normConfigWeight bk G (t : ℂ) σ).re)
    (hw_pair : ∀ n (g : RegPairing d n) (σ : Fin n → Ω),
      0 ≤ (normConfigWeightPairing bk g (t : ℂ) σ).re)
    (data : TruncatedRealSSCData bk d t R ε) :
    Tendsto (fun n ↦ (rrgMeasure d n).real
      {G : SimpleGraph (Fin n) | 0 < (normPartitionFn bk G (t : ℂ)).re})
      (admissibleFilter d) (𝓝 1) ∧
    Tendsto (fun n ↦ ∫ G, (∑ σ : Fin n → Ω, ∑ τ : Fin n → Ω,
      if ∃ a b : Ω, ε ≤ |empiricalOverlap σ τ a b - R a b| then
        gibbsProb bk G t σ * gibbsProb bk G t τ else 0) ∂rrgMeasure d n)
      (admissibleFilter d) (𝓝 0) := by
  classical
  let nseq : ℕ → ℕ := admissibleSeq d
  have hnseq_adm : ∀ k, AdmissibleN d (nseq k) := admissibleSeq_admissible hd
  have hnseq_tend : Tendsto nseq atTop (admissibleFilter d) := admissibleSeq_tendsto hd
  let _ : ∀ k, MeasurableSpace (RegPairing d (nseq k)) :=
    fun k ↦ instMeasurableSpaceRegPairing d (nseq k)
  let _ : ∀ k, DiscreteMeasurableSpace (RegPairing d (nseq k)) :=
    fun k ↦ instDiscreteMeasurableSpaceRegPairing d (nseq k)
  let _ : ∀ k, IsProbabilityMeasure (cmMeasure d (nseq k)) :=
    fun k ↦ isProbabilityMeasure_cmMeasure (hnseq_adm k)
  let A : ℕ → ℝ := fun k ↦ ∫ g, truncatedRealZ bk (data.E (nseq k)) g t ∂cmMeasure d (nseq k)
  let F : ∀ k, RegPairing d (nseq k) → ℝ := fun k g ↦
    truncatedRealZ bk (data.E (nseq k)) g t / A k
  have hA_pos : ∀ᶠ k in atTop, 0 < A k := hnseq_tend.eventually data.hA_pos
  have hZ_nn : ∀ n (g : RegPairing d n), 0 ≤ (normPartitionFnPairing bk g (t : ℂ)).re := fun n g ↦
    by simpa only [normPartitionFnPairing, Complex.re_sum] using
      Finset.sum_nonneg fun σ _ ↦ hw_pair n g σ
  have hY_nn : ∀ k g, 0 ≤ truncatedRealZ bk (data.E (nseq k)) g t := fun k g ↦ by
    unfold truncatedRealZ; split_ifs
    · exact hZ_nn (nseq k) g
    · exact le_rfl
  have hF_nn : ∀ᶠ k in atTop, ∀ᵐ g ∂cmMeasure d (nseq k), 0 ≤ F k g := by
    filter_upwards [hA_pos] with k hk
    exact ae_of_all _ fun g ↦ div_nonneg (hY_nn k g) hk.le
  have hlam_pos : ∀ ℓ ≥ 1, 0 < cyclePoissonMean d ℓ := fun _ hℓ ↦
    cyclePoissonMean_pos (by omega) hℓ
  have hB1 : ∀ (m : ℕ) (c : Fin m → ℕ),
      Tendsto (fun k ↦ (cmMeasure d (nseq k)).real
        {g | ∀ i : Fin m, shortCycleCount d (nseq k) (i.1 + 1) g = c i})
        atTop (𝓝 (poissonPointProb (cyclePoissonMean d) m c)) :=
    cm_shortCycles_tendsto_poisson_comp (by omega)
      (hnseq_tend.mono_right (admissibleFilter_le_evenProdFilter d))
  have hB2 : ∀ (m : ℕ) (j : Fin m → ℕ),
      (∀ᶠ k in atTop, Integrable (fun g ↦
        F k g * ∏ i : Fin m, ((shortCycleCount d (nseq k) (i.1 + 1) g).descFactorial (j i) : ℝ))
        (cmMeasure d (nseq k))) ∧
      Tendsto (fun k ↦ ∫ g,
        F k g * ∏ i : Fin m, ((shortCycleCount d (nseq k) (i.1 + 1) g).descFactorial (j i) : ℝ)
        ∂cmMeasure d (nseq k))
        atTop (𝓝 (∏ i : Fin m,
          (cyclePoissonMean d (i.1 + 1) *
            (1 + (cycleFactorDelta bk (i.1 + 1) (t : ℂ)).re)) ^ j i)) := by
    intro m j
    refine ⟨Eventually.of_forall fun _ ↦ Integrable.of_finite, ?_⟩
    refine ((data.hB2 m j).comp hnseq_tend).congr fun k ↦ ?_
    dsimp only [Function.comp_apply, F, A]
    rw [← integral_div]
    refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
    dsimp only
    rw [div_mul_eq_mul_div]
  have hB4 : (∀ᶠ k in atTop, Integrable (fun g ↦ (F k g) ^ 2) (cmMeasure d (nseq k))) ∧
      ∀ η > 0, ∀ᶠ k in atTop,
        ∫ g, (F k g) ^ 2 ∂cmMeasure d (nseq k) ≤
          Real.exp (∑' j : ℕ,
            cyclePoissonMean d (j + 1) * (cycleFactorDelta bk (j + 1) (t : ℂ)).re ^ 2) + η := by
    refine ⟨Eventually.of_forall fun _ ↦ Integrable.of_finite, fun η hη ↦ ?_⟩
    filter_upwards [hnseq_tend.eventually (data.hB4 η hη)] with k hk
    have hEq : (∫ g, (F k g) ^ 2 ∂cmMeasure d (nseq k)) =
        (∫ g, (truncatedRealZ bk (data.E (nseq k)) g t) ^ 2 ∂cmMeasure d (nseq k)) / (A k) ^ 2 := by
      dsimp only [F, A]
      rw [← integral_div]
      refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
      dsimp only
      rw [div_pow]
    rw [hEq]
    exact hk
  obtain ⟨hlower, hpos_lim⟩ := janson_ssc_lower_tail_given_simple
    (Ω := fun k ↦ RegPairing d (nseq k)) (μ := fun k ↦ cmMeasure d (nseq k))
    (F := F) (X := fun k ℓ g ↦ shortCycleCount d (nseq k) ℓ g)
    (lam := cyclePoissonMean d) (δ := fun ℓ ↦ (cycleFactorDelta bk ℓ (t : ℂ)).re)
    hlam_pos (Eventually.of_forall fun _ ↦ measurable_of_countable _) hF_nn
    (Eventually.of_forall fun _ _ _ ↦ measurable_of_countable _)
    hB1 hB2 data.hsum hB4 data.hdelta_ne
  constructor
  · -- Part (a): `whp` positivity of `(normPartitionFn bk G t).re` under `rrgMeasure d n`.
    rw [tendsto_admissibleFilter_iff_comp_admissibleSeq hd]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hpos_lim tendsto_const_nhds ?_ ?_
    · filter_upwards [hA_pos] with k hk
      rw [rrgMeasure_real_eq_cmMeasure_shortCycles_div]
      refine div_le_div_of_nonneg_right (measureReal_mono ?_) measureReal_nonneg
      intro g ⟨hFg, h1, h2⟩
      refine ⟨?_, h1, h2⟩
      have hsimp : SimpleGraph.IsSimplePairing g :=
        (shortCycleCount_one_two_eq_zero_iff_isSimplePairing g).mp ⟨h1, h2⟩
      have hYg : 0 < truncatedRealZ bk (data.E (nseq k)) g t :=
        (div_pos_iff_of_pos_right hk).mp hFg
      have hgE : g ∈ data.E (nseq k) := by
        by_contra hnot; simp [truncatedRealZ, hnot] at hYg
      have hZg : 0 < (normPartitionFnPairing bk g (t : ℂ)).re := by
        simpa [truncatedRealZ, hgE] using hYg
      rwa [normPartitionFnPairing_eq_of_isSimplePairing bk hsimp (t : ℂ)] at hZg
    · filter_upwards [hnseq_tend.eventually
        (eventually_isProbabilityMeasure_rrgMeasure hd)] with k _
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  · -- Part (b): Overlap concentration via Janson lower tail + Markov splitting.
    let q : ℕ → ℝ := fun k ↦
      (∫ g, (if g ∈ data.E (nseq k) then badOverlapPairSum bk t R ε g else 0)
        ∂cmMeasure d (nseq k)) / (A k) ^ 2
    have hq_lim : Tendsto q atTop (𝓝 0) := data.hoverlap.comp hnseq_tend
    have hbad_nn : ∀ n (g : RegPairing d n), 0 ≤ badOverlapPairSum bk t R ε g := fun n g ↦
      Finset.sum_nonneg fun σ _ ↦ Finset.sum_nonneg fun τ _ ↦ by
        split_ifs
        · exact mul_nonneg (hw_pair n g σ) (hw_pair n g τ)
        · exact le_rfl
    have hq_nn : ∀ k, 0 ≤ q k := fun k ↦
      div_nonneg (integral_nonneg fun g ↦ by
        split_ifs
        · exact hbad_nn (nseq k) g
        · exact le_rfl) (sq_nonneg _)
    let eps : ℕ → ℝ := fun k ↦ Real.sqrt (Real.sqrt (q k)) + 1 / ((k : ℝ) + 1)
    have heps_pos : ∀ k, 0 < eps k := fun k ↦ by
      dsimp only [eps]; positivity
    have heps_lim : Tendsto eps atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ Real.sqrt (Real.sqrt (q k))) atTop (𝓝 0) := by
        simpa [Function.comp_def] using
          (Real.continuous_sqrt.comp Real.continuous_sqrt).continuousAt.tendsto.comp hq_lim
      have h2 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [eps] using h1.add h2
    have hsimp_lim : Tendsto (fun k ↦ (cmMeasure d (nseq k)).real
        {g : RegPairing d (nseq k) | SimpleGraph.IsSimplePairing g})
        atTop (𝓝 (Real.exp (-(((d : ℝ) ^ 2 - 1) / 4)))) :=
      (cm_isSimplePairing_tendsto (by omega)).comp
        (hnseq_tend.mono_right (admissibleFilter_le_evenProdFilter d))
    have hp_pos : 0 < Real.exp (-(((d : ℝ) ^ 2 - 1) / 4)) := Real.exp_pos _
    have htail_lim : Tendsto (fun k ↦
        (cmMeasure d (nseq k)).real {g | F k g < eps k ∧
            shortCycleCount d (nseq k) 1 g = 0 ∧ shortCycleCount d (nseq k) 2 g = 0} /
          (cmMeasure d (nseq k)).real {g |
            shortCycleCount d (nseq k) 1 g = 0 ∧ shortCycleCount d (nseq k) 2 g = 0} +
        Real.sqrt (q k) / (cmMeasure d (nseq k)).real
          {g : RegPairing d (nseq k) | SimpleGraph.IsSimplePairing g}) atTop (𝓝 0) := by
      have h2 : Tendsto (fun k ↦ Real.sqrt (q k) / (cmMeasure d (nseq k)).real
          {g : RegPairing d (nseq k) | SimpleGraph.IsSimplePairing g}) atTop (𝓝 0) := by
        have hsq : Tendsto (fun k ↦ Real.sqrt (q k)) atTop (𝓝 0) := by
          simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hq_lim
        simpa [Pi.div_def] using hsq.div hsimp_lim hp_pos.ne'
      simpa using (hlower eps heps_lim).add h2
    let Φ : ∀ n, SimpleGraph (Fin n) → ℝ := fun n G ↦
      ∑ σ : Fin n → Ω, ∑ τ : Fin n → Ω,
        if ∃ a b : Ω, ε ≤ |empiricalOverlap σ τ a b - R a b| then
          gibbsProb bk G t σ * gibbsProb bk G t τ else 0
    have hΦ_bounds : ∀ n (G : SimpleGraph (Fin n)), 0 ≤ Φ n G ∧ Φ n G ≤ 1 := fun n G ↦ by
      have hnn : ∀ σ, 0 ≤ gibbsProb bk G t σ := gibbsProb_nonneg bk G t (hw_graph n G)
      refine ⟨Finset.sum_nonneg fun σ _ ↦ Finset.sum_nonneg fun τ _ ↦ by
          split_ifs
          · exact mul_nonneg (hnn σ) (hnn τ)
          · exact le_rfl, ?_⟩
      calc Φ n G
          ≤ ∑ σ : Fin n → Ω, ∑ τ : Fin n → Ω, gibbsProb bk G t σ * gibbsProb bk G t τ := by
            refine Finset.sum_le_sum fun σ _ ↦ Finset.sum_le_sum fun τ _ ↦ ?_
            split_ifs
            · exact le_rfl
            · exact mul_nonneg (hnn σ) (hnn τ)
        _ = (∑ σ : Fin n → Ω, gibbsProb bk G t σ) * ∑ τ : Fin n → Ω, gibbsProb bk G t τ := by
            rw [Finset.sum_mul_sum]
        _ = 1 := by rw [sum_gibbsProb, mul_one]
    rw [tendsto_admissibleFilter_iff_comp_admissibleSeq hd]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail_lim
      (Eventually.of_forall fun k ↦ integral_nonneg fun G ↦ (hΦ_bounds (nseq k) G).1) ?_
    filter_upwards [hA_pos, hsimp_lim.eventually (lt_mem_nhds hp_pos)] with k hkA hsimp_pos
    let S : Set (RegPairing d (nseq k)) := {g | SimpleGraph.IsSimplePairing g}
    let L : Set (RegPairing d (nseq k)) := {g | F k g < eps k ∧ SimpleGraph.IsSimplePairing g}
    let Gset : Set (RegPairing d (nseq k)) := {g | eps k ≤ F k g ∧ SimpleGraph.IsSimplePairing g}
    have hdisj : Disjoint L Gset := Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1.1 h2.1
    have hun : L ∪ Gset = S := by
      ext g; simp only [Set.mem_union, L, Gset, S, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.elim And.right And.right, fun h ↦
        (lt_or_ge (F k g) (eps k)).elim (fun hlt ↦ Or.inl ⟨hlt, h⟩) (fun hge ↦ Or.inr ⟨hge, h⟩)⟩
    have hsplit : (∫ g in S, Φ (nseq k) (SimpleGraph.pairingToSimpleGraph g)
          ∂cmMeasure d (nseq k)) =
        (∫ g in L, Φ (nseq k) (SimpleGraph.pairingToSimpleGraph g) ∂cmMeasure d (nseq k)) +
        (∫ g in Gset, Φ (nseq k) (SimpleGraph.pairingToSimpleGraph g) ∂cmMeasure d (nseq k)) := by
      rw [← hun, setIntegral_union hdisj trivial
        Integrable.of_finite.integrableOn Integrable.of_finite.integrableOn]
    have hL_le : (∫ g in L, Φ (nseq k) (SimpleGraph.pairingToSimpleGraph g)
          ∂cmMeasure d (nseq k)) ≤ (cmMeasure d (nseq k)).real L := by
      calc (∫ g in L, Φ (nseq k) (SimpleGraph.pairingToSimpleGraph g) ∂cmMeasure d (nseq k))
          ≤ ∫ _ in L, (1 : ℝ) ∂cmMeasure d (nseq k) :=
            setIntegral_mono_on Integrable.of_finite.integrableOn Integrable.of_finite.integrableOn
              trivial fun g _ ↦ (hΦ_bounds (nseq k) _).2
        _ = (cmMeasure d (nseq k)).real L := by rw [setIntegral_const, smul_eq_mul, mul_one]
    have hG_le : (∫ g in Gset, Φ (nseq k) (SimpleGraph.pairingToSimpleGraph g)
          ∂cmMeasure d (nseq k)) ≤ Real.sqrt (q k) := by
      have hpw : ∀ g ∈ Gset, Φ (nseq k) (SimpleGraph.pairingToSimpleGraph g) ≤
          (if g ∈ data.E (nseq k) then badOverlapPairSum bk t R ε g else 0) /
            (eps k * A k) ^ 2 := by
        intro g ⟨hge, hsimp⟩
        have hY_ge : eps k * A k ≤ truncatedRealZ bk (data.E (nseq k)) g t :=
          (le_div_iff₀ hkA).mp hge
        have hY_pos : 0 < truncatedRealZ bk (data.E (nseq k)) g t :=
          lt_of_lt_of_le (mul_pos (heps_pos k) hkA) hY_ge
        have hgE : g ∈ data.E (nseq k) := by
          by_contra hnot; simp [truncatedRealZ, hnot] at hY_pos
        have hZ_eq : (normPartitionFn bk (SimpleGraph.pairingToSimpleGraph g) (t : ℂ)).re =
            truncatedRealZ bk (data.E (nseq k)) g t := by
          rw [← normPartitionFnPairing_eq_of_isSimplePairing bk hsimp (t : ℂ)]
          simp [truncatedRealZ, hgE]
        have hΦ_eq : Φ (nseq k) (SimpleGraph.pairingToSimpleGraph g) =
            badOverlapPairSum bk t R ε g / (truncatedRealZ bk (data.E (nseq k)) g t) ^ 2 := by
          dsimp only [Φ, badOverlapPairSum]
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun τ _ ↦ ?_
          split_ifs
          · simp only [gibbsProb, hZ_eq, hY_pos.ne', ↓reduceIte,
              normConfigWeightPairing_eq_of_isSimplePairing bk hsimp (t : ℂ)]
            ring
          · rw [zero_div]
        rw [hΦ_eq]; simp only [hgE, ↓reduceIte]
        exact div_le_div_of_nonneg_left (hbad_nn (nseq k) g)
          (sq_pos_of_pos (mul_pos (heps_pos k) hkA))
          (pow_le_pow_left₀ (mul_pos (heps_pos k) hkA).le hY_ge 2)
      have h1 : (∫ g in Gset, Φ (nseq k) (SimpleGraph.pairingToSimpleGraph g)
            ∂cmMeasure d (nseq k)) ≤ q k / (eps k) ^ 2 := by
        calc (∫ g in Gset, Φ (nseq k) (SimpleGraph.pairingToSimpleGraph g) ∂cmMeasure d (nseq k))
            ≤ ∫ g in Gset, (if g ∈ data.E (nseq k) then badOverlapPairSum bk t R ε g else 0) /
                (eps k * A k) ^ 2 ∂cmMeasure d (nseq k) :=
              setIntegral_mono_on Integrable.of_finite.integrableOn
                Integrable.of_finite.integrableOn trivial hpw
          _ ≤ ∫ g, (if g ∈ data.E (nseq k) then badOverlapPairSum bk t R ε g else 0) /
                (eps k * A k) ^ 2 ∂cmMeasure d (nseq k) :=
              setIntegral_le_integral Integrable.of_finite (ae_of_all _ fun g ↦
                div_nonneg (by
                  split_ifs
                  · exact hbad_nn (nseq k) g
                  · exact le_rfl) (sq_nonneg _))
          _ = q k / (eps k) ^ 2 := by rw [integral_div, mul_pow, ← div_div, div_right_comm]
      have h2 : q k / (eps k) ^ 2 ≤ Real.sqrt (q k) := by
        have hsq_le : Real.sqrt (q k) ≤ (eps k) ^ 2 := by
          have hle : Real.sqrt (Real.sqrt (q k)) ≤ eps k := by
            dsimp only [eps]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
          have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
          rwa [Real.sq_sqrt (Real.sqrt_nonneg _)] at hsq
        rw [div_le_iff₀ (sq_pos_of_pos (heps_pos k))]
        calc q k = Real.sqrt (q k) * Real.sqrt (q k) := (Real.mul_self_sqrt (hq_nn k)).symm
          _ ≤ Real.sqrt (q k) * (eps k) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq_le (Real.sqrt_nonneg _)
      exact h1.trans h2
    have hL_eq : (cmMeasure d (nseq k)).real L =
        (cmMeasure d (nseq k)).real {g | F k g < eps k ∧
          shortCycleCount d (nseq k) 1 g = 0 ∧ shortCycleCount d (nseq k) 2 g = 0} := by
      congr 1; ext g; simp [L, shortCycleCount_one_two_eq_zero_iff_isSimplePairing]
    have hS_eq : (cmMeasure d (nseq k)).real S =
        (cmMeasure d (nseq k)).real {g |
          shortCycleCount d (nseq k) 1 g = 0 ∧ shortCycleCount d (nseq k) 2 g = 0} := by
      congr 1; ext g; simp [S, shortCycleCount_one_two_eq_zero_iff_isSimplePairing]
    change ∫ G, Φ (nseq k) G ∂rrgMeasure d (nseq k) ≤ _
    rw [integral_rrgMeasure_eq_cmMeasure_div, hsplit, add_div, ← hL_eq, ← hS_eq]
    exact add_le_add (div_le_div_of_nonneg_right hL_le hsimp_pos.le)
      (div_le_div_of_nonneg_right hG_le hsimp_pos.le)

/-- Helper: at the proper-coloring endpoint `β = 0` (`d ≥ 3`, `q ≥ 3`) under `StrictKS`,
`∑_{ℓ ≥ 1} λ_ℓ (Re δ_ℓ(0))² < ∞` and `1 + Re δ_ℓ(0) ≠ 0` for all `ℓ ≥ 3`. -/
theorem potts_zero_cycleFactor_real_summable_and_ne_zero {d q : ℕ} (hd : 3 ≤ d) (hq : 3 ≤ q)
    (hKS : StrictKS (pottsKernel d q) d 0) :
    Summable (fun k : ℕ ↦
      cyclePoissonMean d (k + 1) * (cycleFactorDelta (pottsKernel d q) (k + 1) 0).re ^ 2) ∧
    ∀ ℓ ≥ 3, 1 + (cycleFactorDelta (pottsKernel d q) ℓ 0).re ≠ 0 := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
  have hqR : (3 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq
  have hd1_nn : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
  have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hdenC : (q : ℂ) - 1 + (0 : ℂ) ≠ 0 := by rw [add_zero]; exact_mod_cast hqm1_pos.ne'
  have hδ_re : ∀ ℓ ≥ 1, (cycleFactorDelta (pottsKernel d q) ℓ 0).re =
      ((q : ℝ) - 1) * (-1 / ((q : ℝ) - 1)) ^ ℓ := fun ℓ hℓ ↦ by
    rw [cycleFactorDelta_potts d (by omega) hdenC hℓ, pottsKappa]
    have hEq : ((q : ℂ) - 1) * (-(1 - (0 : ℂ)) / ((q : ℂ) - 1 + 0)) ^ ℓ =
        ((((q : ℝ) - 1) * (-1 / ((q : ℝ) - 1)) ^ ℓ : ℝ) : ℂ) := by push_cast; simp
    rw [hEq, Complex.ofReal_re]
  have hks_lt : ((d : ℝ) - 1) / ((q : ℝ) - 1) ^ 2 < 1 := by
    have hks := (strictKS_potts_iff d (by omega) le_rfl zero_le_one).mp hKS
    have h1 : (1 - (0 : ℝ)) / ((q : ℝ) - 1 + 0) = 1 / ((q : ℝ) - 1) := by ring
    rwa [h1, one_div, inv_pow, ← div_eq_mul_inv] at hks
  constructor
  · let ρ : ℝ := ((d : ℝ) - 1) / ((q : ℝ) - 1) ^ 2
    have hρ0 : 0 ≤ ρ := div_nonneg hd1_nn (sq_nonneg _)
    have hgeom : Summable (fun k : ℕ ↦ ((q : ℝ) - 1) ^ 2 * ρ * ρ ^ k) :=
      (summable_geometric_of_lt_one hρ0 hks_lt).mul_left _
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (cyclePoissonMean_nonneg (by omega) _)
        (sq_nonneg _)) (fun k ↦ ?_) hgeom
    rw [hδ_re (k + 1) (Nat.succ_pos k)]
    have hlam : cyclePoissonMean d (k + 1) ≤ ((d : ℝ) - 1) ^ (k + 1) := by
      unfold cyclePoissonMean
      have hden : (1 : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact div_le_self (by positivity) hden
    have hsq : (((q : ℝ) - 1) * (-1 / ((q : ℝ) - 1)) ^ (k + 1)) ^ 2 =
        ((q : ℝ) - 1) ^ 2 * (1 / ((q : ℝ) - 1) ^ 2) ^ (k + 1) := by
      rw [mul_pow, ← pow_mul, mul_comm (k + 1) 2, pow_mul, div_pow]; congr 2; ring
    rw [hsq]
    calc cyclePoissonMean d (k + 1) * (((q : ℝ) - 1) ^ 2 * (1 / ((q : ℝ) - 1) ^ 2) ^ (k + 1))
        ≤ ((d : ℝ) - 1) ^ (k + 1) * (((q : ℝ) - 1) ^ 2 * (1 / ((q : ℝ) - 1) ^ 2) ^ (k + 1)) :=
          mul_le_mul_of_nonneg_right hlam (by positivity)
      _ = ((q : ℝ) - 1) ^ 2 * ρ * ρ ^ k := by
          rw [mul_left_comm, ← mul_pow, mul_one_div]; dsimp only [ρ]
          rw [pow_succ' (((d : ℝ) - 1) / ((q : ℝ) - 1) ^ 2) k]; ring
  · intro ℓ hℓ
    rw [hδ_re ℓ (by omega)]
    have habs : |((q : ℝ) - 1) * (-1 / ((q : ℝ) - 1)) ^ ℓ| < 1 := by
      rw [abs_mul, abs_of_pos hqm1_pos, abs_pow, abs_div, abs_neg, abs_one, abs_of_pos hqm1_pos,
        one_div, inv_pow, show ℓ = 1 + (ℓ - 1) by omega, pow_add, pow_one, mul_inv,
        ← mul_assoc, mul_inv_cancel₀ hqm1_pos.ne', one_mul]
      exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by linarith) (by omega))
    linarith [(abs_lt.mp habs).1]

/-- **Section 4.4 / Lemma 4.26 (`lem:coloring-variational-rs-converse`) from Janson-SSC data**:
for `d ≥ 3` and `q ≥ 3`, if for every overlap tolerance `ε > 0` around `U_q ⊗ U_q` there exists
`TruncatedRealSSCData (pottsKernel d q) d 0 (fun _ _ ↦ 1 / (q : ℝ) ^ 2) ε`, then:
(a) `G ∼ 𝒢_{n,d}` is `q`-colorable (`0 < (pottsPartitionFn G q 0).re`) with probability `→ 1`, and
(b) the uniform proper-coloring Gibbs measure satisfies geometric replica symmetry
    `IsReplicaSymmetric (pottsKernel d q) d 0`. -/
theorem coloring_rs_and_colorable_of_truncated_ssc {d q : ℕ} (hd : 3 ≤ d) (hq : 3 ≤ q)
    (hdata : ∀ ε > 0,
      TruncatedRealSSCData (pottsKernel d q) d 0 (fun _ _ ↦ 1 / ((q : ℝ) ^ 2)) ε) :
    Tendsto (fun n ↦ (rrgMeasure d n).real
      {G : SimpleGraph (Fin n) | 0 < (pottsPartitionFn G q 0).re})
      (admissibleFilter d) (𝓝 1) ∧
    IsReplicaSymmetric (pottsKernel d q) d 0 := by
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  have hqR : (3 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq
  have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
  have hqm1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hdenC : (q : ℂ) - 1 + (0 : ℂ) ≠ 0 := by rw [add_zero]; exact_mod_cast hqm1.ne'
  have hP0 : ∀ a b : Fin q,
      ((pottsKernel d q).P (0 : ℂ) a b).im = 0 ∧ 0 ≤ ((pottsKernel d q).P (0 : ℂ) a b).re := by
    intro a b
    simp only [pottsKernel]
    have hEq : (if a = b then (0 : ℂ) else 1) / ((q : ℂ) * ((q : ℂ) - 1 + 0)) =
        (((if a = b then (0 : ℝ) else 1) / ((q : ℝ) * ((q : ℝ) - 1)) : ℝ) : ℂ) := by
      split_ifs <;> push_cast <;> simp
    rw [hEq, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, div_nonneg (by split_ifs <;> norm_num) (by positivity)⟩
  have hπ0 : ∀ a : Fin q, 0 < ((pottsKernel d q).π (0 : ℂ) a).re := fun a ↦ by
    rw [pottsKernel_π d (by omega) hdenC a]
    have hEq : (1 : ℂ) / (q : ℂ) = ((1 / (q : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hEq, Complex.ofReal_re]; positivity
  have hw_graph : ∀ n (G : SimpleGraph (Fin n)) (σ : Fin n → Fin q),
      0 ≤ (normConfigWeight (pottsKernel d q) G (0 : ℂ) σ).re := fun _ G σ ↦
    (normConfigWeight_real_nonneg_of_P_nonneg (pottsKernel d q) G hP0 hπ0 σ).2
  have hw_pair : ∀ n (g : RegPairing d n) (σ : Fin n → Fin q),
      0 ≤ (normConfigWeightPairing (pottsKernel d q) g (0 : ℂ) σ).re := fun _ g σ ↦
    (normConfigWeightPairing_real_nonneg_of_P_nonneg (pottsKernel d q) g hP0 hπ0 σ).2
  constructor
  · have hpos_norm :=
      (pos_and_overlap_concentration_of_truncated_ssc hd hw_graph hw_pair (hdata 1 zero_lt_one)).1
    have hinter := tendsto_rrg_biInter_of_finset hd ({true, false} : Finset Bool)
      (A := fun b n ↦ if b then SimpleGraph.prescribedDegreeSet (fun _ : Fin n ↦ d)
        else {G : SimpleGraph (Fin n) | 0 < (normPartitionFn (pottsKernel d q) G 0).re})
      (fun b _ ↦ by
        cases b
        · simpa using hpos_norm
        · simpa using tendsto_rrg_prescribedDegreeSet' hd)
    refine tendsto_rrg_of_subset hd (fun n G hG ↦ ?_) hinter
    simp only [Set.mem_iInter, Finset.mem_insert, Finset.mem_singleton] at hG
    have hGdeg : G ∈ SimpleGraph.prescribedDegreeSet (fun _ : Fin n ↦ d) :=
      by simpa using hG true (Or.inl rfl)
    have hGpos : 0 < (normPartitionFn (pottsKernel d q) G 0).re :=
      by simpa using hG false (Or.inr rfl)
    obtain ⟨g, hg, rfl⟩ := exists_simplePairing_of_mem_prescribedDegreeSet hGdeg
    rw [← normPartitionFnPairing_eq_of_isSimplePairing (pottsKernel d q) hg 0,
      normPartitionFnPairing_potts d (by omega) g hdenC] at hGpos
    change 0 < (pottsPartitionFn (SimpleGraph.pairingToSimpleGraph g) q 0).re
    rw [← pottsPartitionFnPairing_eq_of_isSimplePairing hg q 0]
    let c : ℝ := (1 / (q : ℝ)) ^ n * ((q : ℝ) / ((q : ℝ) - 1)) ^ #(pairingEdges g)
    have hc_pos : 0 < c := by dsimp only [c]; positivity
    have hc_eq : (1 / (q : ℂ)) ^ Fintype.card (Fin n) *
        ((q : ℂ) / ((q : ℂ) - 1 + 0)) ^ #(pairingEdges g) = (c : ℂ) := by
      dsimp only [c]; simp only [Fintype.card_fin, add_zero]; push_cast; rfl
    rw [hc_eq, Complex.re_ofReal_mul] at hGpos
    exact (mul_pos_iff_of_pos_left hc_pos).mp hGpos
  · exact isReplicaSymmetric_of_overlap_concentration (pottsKernel d q) hd 0
      (Eventually.of_forall hw_graph)
      (pos_and_overlap_concentration_of_truncated_ssc hd hw_graph hw_pair (hdata 1 zero_lt_one)).1
      (fun _ _ ↦ 1 / ((q : ℝ) ^ 2)) fun ε hε ↦
        (pos_and_overlap_concentration_of_truncated_ssc hd hw_graph hw_pair (hdata ε hε)).2

end ColoringJansonSSC

/-! ### 4. Section 5.4 Master Assembly Wrappers (Theorems 1.2, 1.4 & Corollaries 1.3, 1.5–1.7) -/

section MasterAssembly

/-- **Section 5.4 Coloring-to-Potts Threshold Lemma**: if `q ≥ 3`, `d ≥ 3`, and
`((d : ℝ) : EReal) < dRSB q`, then `betaRSB d q = 0` and variational RS, Condition 1
(`UniqueVariationalMaximizer`), and Condition 2 (`StrictKS`) hold for every `β ∈ (0, 1)`. -/
theorem coloring_betaRSB_eq_zero_of_lt_dRSB {d q : ℕ} (hd : 3 ≤ d) (hq : 3 ≤ q)
    (hd_lt : ((d : ℝ) : EReal) < dRSB q) :
    betaRSB d q = 0 ∧
      ∀ β : ℝ, 0 < β → β < 1 →
        IsVariationalRS (pottsKernel d q) (d : ℝ) β ∧
        UniqueVariationalMaximizer (pottsKernel d q) d β ∧
        StrictKS (pottsKernel d q) d β := by
  have ⟨_, hRS0, _, _⟩ := coloring_variational_conditions_of_lt_dRSB hq hd hd_lt
  have hRS_all : ∀ β : ℝ, 0 < β → β < 1 → IsVariationalRS (pottsKernel d q) (d : ℝ) β :=
    fun β hβ0 hβ1 ↦ potts_isVariationalRS_mono (by omega) (by omega) le_rfl hβ0.le hβ1.le hRS0
  have hemp : ¬ (pottsRSBWitnessSet d q).Nonempty := by
    rintro ⟨β, hβ0, hβ1, ν, hν, hpos⟩
    have hle := hRS_all β hβ0 hβ1 ν hν
    rw [betheFunctional_natCast] at hle
    linarith
  have hβ0 : betaRSB d q = 0 := by simp only [betaRSB, hemp, ↓reduceIte]
  refine ⟨hβ0, fun β hβ0' hβ1 ↦ ?_⟩
  exact ⟨hRS_all β hβ0' hβ1,
    potts_variational_conditions (by omega) (by omega) le_rfl hβ0' hβ1 hRS0⟩

/-- **Theorem 1.2 (`thm:hardcore-zero`) from pointwise variational zero-freeness (Theorem 5.1)**:
for `d ≥ 3` and `0 < δ < alphaRSB d`, pointwise `whp` zero-freeness under Conditions 1–2 yields
`η > 0` such that `hardcoreZ d G` is zero-free on `complexNbhd (realIccC 0 (alphaRSB d - δ)) η`
with probability `→ 1` under `rrgMeasure d n`. -/
theorem hardcore_zero_free_of_pointwise_variational {d : ℕ} (hd : 3 ≤ d)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < alphaRSB d)
    (hpt : ∀ α : ℝ, 0 < α → α < 1 / 2 →
      UniqueVariationalMaximizer (hardcoreKernel d) d α →
      StrictKS (hardcoreKernel d) d α →
      ∃ r > 0, Tendsto (fun n ↦ (rrgMeasure d n).real
        {G : SimpleGraph (Fin n) |
          ∀ z ∈ Metric.closedBall (α : ℂ) r, hardcoreZ d G z ≠ 0})
        (admissibleFilter d) (𝓝 1)) :
    ∃ η > 0, Tendsto (fun n ↦ (rrgMeasure d n).real
      {G : SimpleGraph (Fin n) |
        ∀ z ∈ complexNbhd (realIccC 0 (alphaRSB d - δ)) η, hardcoreZ d G z ≠ 0})
      (admissibleFilter d) (𝓝 1) := by
  have hα_pos : 0 < alphaRSB d - δ := by linarith
  have hα_half : alphaRSB d - δ < 1 / 2 := by linarith [alphaRSB_lt_half hd]
  obtain ⟨η, hη, _, hlim, _⟩ := hardcore_zero_free_sleeve_of_pointwise hd hα_pos hα_half
    fun α hα ↦ by
      have hlt_rsb : α < alphaRSB d := by linarith [hα.2]
      have ⟨_, hUVM, hKS⟩ := hardcore_variational_conditions_of_lt_alphaRSB hd hα.1 hlt_rsb
      obtain ⟨r, hr, hlim⟩ := hpt α hα.1 (hα.2.trans_lt hα_half) hUVM hKS
      exact ⟨2 * r, by linarith, by simpa [show 2 * r / 2 = r by ring] using hlim⟩
  exact ⟨η, hη, hlim⟩

/-- **Corollary 1.3 (`cor:hardcore-counting`) from pointwise variational zero-freeness**:
gives a deterministic polynomial-time approximation algorithm (`hardcoreCountAlg`) with uniform
`(η', C, k)` for all rational `α ∈ (0, alphaRSB d - δ]`, succeeding `whp` under `rrgMeasure d n`. -/
theorem hardcore_counting_of_pointwise_variational {d : ℕ} (hd : 3 ≤ d)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < alphaRSB d)
    (hpt : ∀ α : ℝ, 0 < α → α < 1 / 2 →
      UniqueVariationalMaximizer (hardcoreKernel d) d α →
      StrictKS (hardcoreKernel d) d α →
      ∃ r > 0, Tendsto (fun n ↦ (rrgMeasure d n).real
        {G : SimpleGraph (Fin n) |
          ∀ z ∈ Metric.closedBall (α : ℂ) r, hardcoreZ d G z ≠ 0})
        (admissibleFilter d) (𝓝 1)) :
    ∃ (η' : ℝ) (C k : ℕ), 0 < η' ∧
      ∀ (α : ℚ), 0 < (α : ℝ) → (α : ℝ) ≤ alphaRSB d - δ →
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          (∀ u : Fin n, G.degree u ≤ d) →
          ((hardcoreCountAlg d α η' G ε).steps : ℝ) ≤
            (C : ℝ) * (((n + 1 : ℕ) : ℝ) / ε) ^ k) ∧
        Tendsto (fun n ↦ (rrgMeasure d n).real
          {G : SimpleGraph (Fin n) | open scoped Classical in
            (1 - ε) * (hardcoreZ d G ((α : ℝ) : ℂ)).re ≤ (hardcoreCountAlg d α η' G ε).val ∧
            (hardcoreCountAlg d α η' G ε).val ≤
              (1 + ε) * (hardcoreZ d G ((α : ℝ) : ℂ)).re})
          (admissibleFilter d) (𝓝 1) := by
  obtain ⟨η, hη, hZF⟩ := hardcore_zero_free_of_pointwise_variational hd hδ_pos hδ_lt hpt
  exact hardcore_whp_fptas_of_zero_free_sleeve hd hδ_pos hδ_lt hη hZF

/-- **Theorem 1.4(1) (`thm:potts-zero`) from pointwise variational zero-freeness (Theorem 5.1)**:
for `d ≥ 3`, `q ≥ 2`, and `0 < δ < 1 - betaRSB d q`, yields `η > 0` such that `pottsPartitionFn G q`
is zero-free on `complexNbhd (realIccC (betaRSB d q + δ) 1) η` with probability `→ 1`. -/
theorem potts_zero_free_of_pointwise_variational {d q : ℕ} (hd : 3 ≤ d) (hq : 2 ≤ q)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1 - betaRSB d q)
    (hpt : ∀ β : ℝ, 0 < β → β < 1 →
      UniqueVariationalMaximizer (pottsKernel d q) d β →
      StrictKS (pottsKernel d q) d β →
      ∃ r > 0, Tendsto (fun n ↦ (rrgMeasure d n).real
        {G : SimpleGraph (Fin n) |
          ∀ z ∈ Metric.closedBall (β : ℂ) r, pottsPartitionFn G q z ≠ 0})
        (admissibleFilter d) (𝓝 1)) :
    ∃ η > 0, Tendsto (fun n ↦ (rrgMeasure d n).real
      {G : SimpleGraph (Fin n) |
        ∀ z ∈ complexNbhd (realIccC (betaRSB d q + δ) 1) η, pottsPartitionFn G q z ≠ 0})
      (admissibleFilter d) (𝓝 1) := by
  obtain ⟨η, hη, hlim, _⟩ :=
    potts_zero_free_sleeve_of_pointwise hd hq (β_lo := betaRSB d q + δ) (by linarith)
      fun β hβ ↦ by
        have hgt : betaRSB d q < β := by linarith [hβ.1]
        have hpos : 0 < β := (betaRSB_nonneg d q).trans_lt hgt
        have ⟨_, hUVM, hKS⟩ := potts_variational_conditions_of_betaRSB_lt hd hq hgt hβ.2
        obtain ⟨r, hr, hlim⟩ := hpt β hpos hβ.2 hUVM hKS
        exact ⟨2 * r, by linarith, by simpa [show 2 * r / 2 = r by ring] using hlim⟩
  exact ⟨η, hη, hlim⟩

/-- **Theorem 1.4(2) (`thm:potts-zero`, proper `q`-coloring case)** from pointwise variational
zero-freeness (Theorem 5.1): for `d ≥ 3`, `q ≥ 3`, and `d < dRSB q`, yields `η > 0` such that
`pottsPartitionFn G q` is zero-free on `complexNbhd (realIccC 0 1) η` with probability `→ 1`. -/
theorem coloring_zero_free_of_pointwise_variational {d q : ℕ} (hd : 3 ≤ d) (hq : 3 ≤ q)
    (hd_lt : ((d : ℝ) : EReal) < dRSB q)
    (hpt : ∀ β : ℝ, 0 ≤ β → β < 1 →
      UniqueVariationalMaximizer (pottsKernel d q) d β →
      StrictKS (pottsKernel d q) d β →
      ∃ r > 0, Tendsto (fun n ↦ (rrgMeasure d n).real
        {G : SimpleGraph (Fin n) |
          ∀ z ∈ Metric.closedBall (β : ℂ) r, pottsPartitionFn G q z ≠ 0})
        (admissibleFilter d) (𝓝 1)) :
    ∃ η > 0, Tendsto (fun n ↦ (rrgMeasure d n).real
      {G : SimpleGraph (Fin n) |
        ∀ z ∈ complexNbhd (realIccC 0 1) η, pottsPartitionFn G q z ≠ 0})
      (admissibleFilter d) (𝓝 1) := by
  have ⟨_, _, hUVM0, hKS0⟩ := coloring_variational_conditions_of_lt_dRSB hq hd hd_lt
  have ⟨_, hcond_pos⟩ := coloring_betaRSB_eq_zero_of_lt_dRSB hd hq hd_lt
  obtain ⟨η, hη, hlim, _⟩ :=
    potts_zero_free_sleeve_of_pointwise (q := q) hd (by omega) (β_lo := 0) zero_le_one
      fun β hβ ↦ by
      rcases hβ.1.eq_or_lt with rfl | hβ_pos
      · obtain ⟨r, hr, hlim⟩ := hpt 0 le_rfl zero_lt_one hUVM0 hKS0
        exact ⟨2 * r, by linarith, by simpa [show 2 * r / 2 = r by ring] using hlim⟩
      · have ⟨_, hUVM, hKS⟩ := hcond_pos β hβ_pos hβ.2
        obtain ⟨r, hr, hlim⟩ := hpt β hβ_pos.le hβ.2 hUVM hKS
        exact ⟨2 * r, by linarith, by simpa [show 2 * r / 2 = r by ring] using hlim⟩
  exact ⟨η, hη, hlim⟩

/-- **Corollary 1.5(1) (`cor:potts-counting`)** from pointwise variational zero-freeness:
deterministic polynomial-time approximation algorithm (`pottsCountAlg`) for all rational
`β ∈ [betaRSB d q + δ, 1]`, succeeding `whp` under `rrgMeasure d n`. -/
theorem potts_counting_of_pointwise_variational {d q : ℕ} (hd : 3 ≤ d) (hq : 2 ≤ q)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1 - betaRSB d q)
    (hpt : ∀ β : ℝ, 0 < β → β < 1 →
      UniqueVariationalMaximizer (pottsKernel d q) d β →
      StrictKS (pottsKernel d q) d β →
      ∃ r > 0, Tendsto (fun n ↦ (rrgMeasure d n).real
        {G : SimpleGraph (Fin n) |
          ∀ z ∈ Metric.closedBall (β : ℂ) r, pottsPartitionFn G q z ≠ 0})
        (admissibleFilter d) (𝓝 1)) :
    ∃ (η : ℝ) (C k : ℕ), 0 < η ∧
      ∀ (β : ℚ), betaRSB d q + δ ≤ (β : ℝ) → (β : ℝ) ≤ 1 →
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          (∀ u : Fin n, G.degree u ≤ d) →
          ((pottsCountAlg d q β η G ε).steps : ℝ) ≤
            (C : ℝ) * (((n + 1 : ℕ) : ℝ) / ε) ^ k) ∧
        Tendsto (fun n ↦ (rrgMeasure d n).real
          {G : SimpleGraph (Fin n) | open scoped Classical in
            (1 - ε) * (pottsPartitionFn G q ((β : ℝ) : ℂ)).re ≤
              (pottsCountAlg d q β η G ε).val ∧
            (pottsCountAlg d q β η G ε).val ≤
              (1 + ε) * (pottsPartitionFn G q ((β : ℝ) : ℂ)).re})
          (admissibleFilter d) (𝓝 1) := by
  obtain ⟨η, hη, hZF⟩ := potts_zero_free_of_pointwise_variational hd hq hδ_pos hδ_lt hpt
  obtain ⟨C, k, hF⟩ := potts_whp_fptas_of_zero_free_sleeve hd hq
    (add_nonneg (betaRSB_nonneg d q) hδ_pos.le) (by linarith) hη hZF
  exact ⟨η, C, k, hη, hF⟩

/-- **Corollary 1.5(2) (`cor:potts-counting`, proper `q`-coloring case)** from pointwise
variational zero-freeness: deterministic polynomial-time approximation algorithm (`pottsCountAlg`)
for all rational `β ∈ [0, 1]` (in particular proper `q`-colorings at `β = 0`), succeeding `whp`. -/
theorem coloring_counting_of_pointwise_variational {d q : ℕ} (hd : 3 ≤ d) (hq : 3 ≤ q)
    (hd_lt : ((d : ℝ) : EReal) < dRSB q)
    (hpt : ∀ β : ℝ, 0 ≤ β → β < 1 →
      UniqueVariationalMaximizer (pottsKernel d q) d β →
      StrictKS (pottsKernel d q) d β →
      ∃ r > 0, Tendsto (fun n ↦ (rrgMeasure d n).real
        {G : SimpleGraph (Fin n) |
          ∀ z ∈ Metric.closedBall (β : ℂ) r, pottsPartitionFn G q z ≠ 0})
        (admissibleFilter d) (𝓝 1)) :
    ∃ (η : ℝ) (C k : ℕ), 0 < η ∧
      ∀ (β : ℚ), 0 ≤ (β : ℝ) → (β : ℝ) ≤ 1 →
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          (∀ u : Fin n, G.degree u ≤ d) →
          ((pottsCountAlg d q β η G ε).steps : ℝ) ≤
            (C : ℝ) * (((n + 1 : ℕ) : ℝ) / ε) ^ k) ∧
        Tendsto (fun n ↦ (rrgMeasure d n).real
          {G : SimpleGraph (Fin n) | open scoped Classical in
            (1 - ε) * (pottsPartitionFn G q ((β : ℝ) : ℂ)).re ≤
              (pottsCountAlg d q β η G ε).val ∧
            (pottsCountAlg d q β η G ε).val ≤
              (1 + ε) * (pottsPartitionFn G q ((β : ℝ) : ℂ)).re})
          (admissibleFilter d) (𝓝 1) := by
  obtain ⟨η, hη, hZF⟩ := coloring_zero_free_of_pointwise_variational hd hq hd_lt hpt
  obtain ⟨C, k, hF⟩ := coloring_whp_fptas_of_zero_free_sleeve hd hq hη hZF
  exact ⟨η, C, k, hη, hF⟩

/-- **Corollary 1.6 (`cor:ising-zero`)** from pointwise variational zero-freeness at `q = 2` and
`CojaOghlanLoickMezeiSorkin2022IsingHyp`. -/
theorem ising_zero_free_of_pointwise_variational {d : ℕ} (hd : 3 ≤ d)
    (hIsing : CojaOghlanLoickMezeiSorkin2022IsingHyp)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 2 / (Real.sqrt ((d : ℝ) - 1) + 1))
    (hpt : ∀ β : ℝ, 0 < β → β < 1 →
      UniqueVariationalMaximizer (pottsKernel d 2) d β →
      StrictKS (pottsKernel d 2) d β →
      ∃ r > 0, Tendsto (fun n ↦ (rrgMeasure d n).real
        {G : SimpleGraph (Fin n) |
          ∀ z ∈ Metric.closedBall (β : ℂ) r, pottsPartitionFn G 2 z ≠ 0})
        (admissibleFilter d) (𝓝 1)) :
    ∃ η > 0, Tendsto (fun n ↦ (rrgMeasure d n).real
      {G : SimpleGraph (Fin n) |
        ∀ z ∈ complexNbhd (realIccC
          ((Real.sqrt ((d : ℝ) - 1) - 1) / (Real.sqrt ((d : ℝ) - 1) + 1) + δ) 1) η,
          isingPartitionFn G z ≠ 0})
      (admissibleFilter d) (𝓝 1) :=
  ising_zero_free_sleeve_of_potts hd hIsing hδ_pos hδ_lt fun _ hδ' hδ'_lt ↦
    potts_zero_free_of_pointwise_variational hd (le_refl 2) hδ' hδ'_lt hpt

/-- **Corollary 1.7 (`cor:ising-counting`)** from pointwise variational zero-freeness at `q = 2` and
`CojaOghlanLoickMezeiSorkin2022IsingHyp`. -/
theorem ising_counting_of_pointwise_variational {d : ℕ} (hd : 3 ≤ d)
    (hIsing : CojaOghlanLoickMezeiSorkin2022IsingHyp)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 2 / (Real.sqrt ((d : ℝ) - 1) + 1))
    (hpt : ∀ β : ℝ, 0 < β → β < 1 →
      UniqueVariationalMaximizer (pottsKernel d 2) d β →
      StrictKS (pottsKernel d 2) d β →
      ∃ r > 0, Tendsto (fun n ↦ (rrgMeasure d n).real
        {G : SimpleGraph (Fin n) |
          ∀ z ∈ Metric.closedBall (β : ℂ) r, pottsPartitionFn G 2 z ≠ 0})
        (admissibleFilter d) (𝓝 1)) :
    ∃ (η : ℝ) (C k : ℕ), 0 < η ∧
      ∀ (β : ℚ),
        (Real.sqrt ((d : ℝ) - 1) - 1) / (Real.sqrt ((d : ℝ) - 1) + 1) + δ ≤ (β : ℝ) →
        (β : ℝ) ≤ 1 → ∀ ε : ℝ, 0 < ε → ε < 1 →
          (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
            (∀ u : Fin n, G.degree u ≤ d) →
            ((pottsCountAlg d 2 β η G ε).steps : ℝ) ≤
              (C : ℝ) * (((n + 1 : ℕ) : ℝ) / ε) ^ k) ∧
          Tendsto (fun n ↦ (rrgMeasure d n).real
            {G : SimpleGraph (Fin n) | open scoped Classical in
              (1 - ε) * (isingPartitionFn G ((β : ℝ) : ℂ)).re ≤
                (pottsCountAlg d 2 β η G ε).val ∧
              (pottsCountAlg d 2 β η G ε).val ≤
                (1 + ε) * (isingPartitionFn G ((β : ℝ) : ℂ)).re})
            (admissibleFilter d) (𝓝 1) := by
  have heq := ising_betaRSB_eq hd hIsing
  have hden : 0 < Real.sqrt ((d : ℝ) - 1) + 1 := by linarith [Real.sqrt_nonneg ((d : ℝ) - 1)]
  have h1m : 1 - betaRSB d 2 = 2 / (Real.sqrt ((d : ℝ) - 1) + 1) := by
    rw [heq]; field_simp [hden.ne']; ring
  obtain ⟨η, hη, hZF⟩ :=
    potts_zero_free_of_pointwise_variational hd (le_refl 2) hδ_pos (by linarith) hpt
  obtain ⟨C, k, hF⟩ := ising_whp_fptas_of_zero_free_sleeve hd hIsing hδ_pos hδ_lt hη hZF
  exact ⟨η, C, k, hη, hF⟩

end MasterAssembly

end Papers.arxiv_2610_40510
