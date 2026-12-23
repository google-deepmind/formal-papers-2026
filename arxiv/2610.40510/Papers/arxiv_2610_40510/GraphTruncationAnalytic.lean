module

/-
Source paper: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2 (2026), Section 4.3 (Lemma 4.21) and Appendix E.4 (Step 4).
-/

public import Papers.arxiv_2610_40510.GraphTruncationReal

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Analytic Continuation and Weight Perturbation Bounds for Graph Truncation (Lemma 4.21, Step 4)

Formalization of Step 4 of Appendix E.4 (Lemma 4.21, `lem:graph-truncation`) of Zejia Chen,
Chunyang Wang, and Xinyuan Zhang, *Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold* (arXiv:2610.40510v2).

## Main declarations

* `truncatedPartitionFn`, `holomorphic_truncation_of_real_errors`: Step 4 analytic continuation
  turning real truncation errors plus weight perturbation into Eq. `eq:holomorphic-truncation` and
  the restricted off-box second-moment bound.
* `normConfigWeightPairing_le_of_entrywise_ratio`, `weight_perturbation_hardcore`,
  `weight_perturbation_potts_pos`, `weight_perturbation_potts_zero`,
  `exists_small_x_log_poly_gt_linear`, `holomorphic_truncation_at_zero_of_uniform_family`:
  explicit weight-perturbation bounds (including `C_0 = d` independent of `x` at the coloring
  endpoint `t = 0`) and the full coloring-endpoint analytic continuation theorem.
-/

public section

open Complex Filter Matrix MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Finset

namespace Papers.arxiv_2610_40510

/-! ### 1. Step 4 Analytic Continuation and Weight Perturbation Bounds -/

section AnalyticContinuation

private lemma SafeBetheKernel.partialFirstMoment_pos_gta {d n : ℕ} (heven : Even (d * n))
    {Ω : Type*} [Fintype Ω] {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t) :
    0 < partialFirstMoment d n (d * n / 2) bk t := by
  have hj : 2 * (d * n / 2) ≤ d * n := by rcases heven with ⟨k, hk'⟩; omega
  have hprob : IsProbabilityMeasure (cmPartialMeasure d n (d * n / 2)) :=
    isProbabilityMeasure_cmPartialMeasure hj
  rw [partialFirstMoment, integral_fintype Integrable.of_finite]
  have hsum1 : ∑ g : RegPairing d n, (cmPartialMeasure d n (d * n / 2)).real {g} = 1 := by simp
  have hex : ∃ g₀ : RegPairing d n, 0 < (cmPartialMeasure d n (d * n / 2)).real {g₀} := by
    by_contra hall; push Not at hall
    have h0 : ∑ g : RegPairing d n, (cmPartialMeasure d n (d * n / 2)).real {g} = 0 :=
      Finset.sum_eq_zero fun g _ => le_antisymm (hall g) measureReal_nonneg
    linarith
  rcases hex with ⟨g₀, hg₀⟩
  exact (mul_pos hg₀ (hk.partialPartitionFn_pos g₀)).trans_le (Finset.single_le_sum
    (fun g _ => mul_nonneg measureReal_nonneg (hk.partialPartitionFn_pos g).le)
    (Finset.mem_univ g₀))


private lemma cmMeasure_real_singleton_eq_zero_of_not_pairing_gta {d n : ℕ} {g : RegPairing d n}
    (hg : ¬ SimpleGraph.IsPairing g) : (cmMeasure d n).real {g} = 0 := by
  rw [cmMeasure, SimpleGraph.configPairingMeasure_def, Measure.real,
    Finset.uniformOn_coe_finset_apply_singleton]
  simp [SimpleGraph.mem_pairingFinset, hg]


/-- Truncated normalized partition function `Y_n(z) = 𝒵_g(z) 1_{g ∈ E}` on a pairing `g`
(Lemma 4.21, Eq. `eq:holomorphic-truncation`). -/
@[expose] noncomputable def truncatedPartitionFn {d n : ℕ} {Ω : Type*} [Fintype Ω]
    (bk : BetheKernel Ω) (E : Set (RegPairing d n)) (g : RegPairing d n) (z : ℂ) : ℂ :=
  open scoped Classical in
  if g ∈ E then normPartitionFnPairing bk g z else 0

/-- **Step 4 of Appendix E.4 (Analytic continuation from real truncation errors)**:
given Eq. `eq:three-truncation-errors` at real `x` with rate `c_tr`, an entrywise/configuration
weight perturbation `‖w_g(σ, z)‖ ≤ w_g(σ, x) * exp(δ n)` on a complex domain `D`, and a uniform
first-moment ratio `a_n(x) ≤ M_a * ‖a_n(z)‖` on `D`, all three bounds of Lemma 4.21
(Eq. `eq:holomorphic-truncation` and the restricted off-box second moment on `E`) hold uniformly
for `z, w ∈ D` with exponent `c_tr - 2 δ`. -/
theorem holomorphic_truncation_of_real_errors {d n : ℕ} (heven : Even (d * n))
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {bk : BetheKernel Ω} {x : ℝ}
    (hk : SafeBetheKernel bk x) (B : Set (Ω → Ω → ℝ)) (E : Set (RegPairing d n))
    {D : Set ℂ} {c_tr δ M_a : ℝ} (hδ : 0 ≤ δ) (hM_a : 0 < M_a)
    (herr :
      let a := partialFirstMoment d n (d * n / 2) bk x
      open scoped Classical in
      (∫ g, (if g ∈ Eᶜ then partialPartitionFn bk g x else 0) ∂cmMeasure d n) / a +
      (∫ g, (if g ∈ Eᶜ then partialLocalSecondMoment bk B g x else 0) ∂cmMeasure d n) / a ^ 2 +
      (∫ g, (if g ∈ E then (partialPartitionFn bk g x) ^ 2 -
        partialLocalSecondMoment bk B g x else 0) ∂cmMeasure d n) / a ^ 2 ≤
        Real.exp (-c_tr * (n : ℝ)))
    (hwt : ∀ z ∈ D, ∀ g : RegPairing d n, SimpleGraph.IsPairing g → ∀ σ : Fin n → Ω,
      ‖normConfigWeightPairing bk g z σ‖ ≤
        partialConfigWeight bk g x σ * Real.exp (δ * (n : ℝ)))
    (ha_ratio : ∀ z ∈ D,
      partialFirstMoment d n (d * n / 2) bk x ≤ M_a * ‖cmFirstMoment d n bk z‖) :
    ∀ z ∈ D, ∀ w ∈ D,
      ‖(∫ g, truncatedPartitionFn bk E g z ∂cmMeasure d n) - cmFirstMoment d n bk z‖ ≤
        M_a * Real.exp (-(c_tr - 2 * δ) * (n : ℝ)) * ‖cmFirstMoment d n bk z‖ ∧
      ‖(∫ g, truncatedPartitionFn bk E g z * truncatedPartitionFn bk E g w ∂cmMeasure d n) -
          cmLocalSecondMoment d n bk B z w‖ ≤
        M_a ^ 2 * Real.exp (-(c_tr - 2 * δ) * (n : ℝ)) *
          ‖cmFirstMoment d n bk z * cmFirstMoment d n bk w‖ ∧
      ‖open scoped Classical in
        ∫ g, (if g ∈ E then
          normPartitionFnPairing bk g z * normPartitionFnPairing bk g w -
            localSecondMomentPairing bk B g z w else 0) ∂cmMeasure d n‖ ≤
        M_a ^ 2 * Real.exp (-(c_tr - 2 * δ) * (n : ℝ)) *
          ‖cmFirstMoment d n bk z * cmFirstMoment d n bk w‖ := by
  classical
  have hj : 2 * (d * n / 2) ≤ d * n := by rcases heven with ⟨k, hk'⟩; omega
  have hprob_cm : IsProbabilityMeasure (cmMeasure d n) := by
    rw [← cmPartialMeasure_max_eq_cmMeasure heven]; exact isProbabilityMeasure_cmPartialMeasure hj
  let a := partialFirstMoment d n (d * n / 2) bk x
  have ha_pos : 0 < a := hk.partialFirstMoment_pos_gta heven
  have ht1_nn : 0 ≤ (∫ g, (if g ∈ Eᶜ then partialPartitionFn bk g x else 0) ∂cmMeasure d n) / a :=
    div_nonneg (integral_nonneg fun g => by
      split_ifs
      · exact (hk.partialPartitionFn_pos g).le
      · exact le_rfl) ha_pos.le
  have ht2_nn : 0 ≤ (∫ g, (if g ∈ Eᶜ then partialLocalSecondMoment bk B g x else 0)
      ∂cmMeasure d n) / a ^ 2 :=
    div_nonneg (integral_nonneg fun g => by
      split_ifs
      · exact partialLocalSecondMoment_nonneg hk B g
      · exact le_rfl) (sq_nonneg a)
  have ht3_nn : 0 ≤ (∫ g, (if g ∈ E then (partialPartitionFn bk g x) ^ 2 -
      partialLocalSecondMoment bk B g x else 0) ∂cmMeasure d n) / a ^ 2 :=
    div_nonneg (integral_nonneg fun g => by
      split_ifs
      · exact sub_nonneg.mpr (partialLocalSecondMoment_le_sq hk B g)
      · exact le_rfl) (sq_nonneg a)
  have herr1 : (∫ g, (if g ∈ Eᶜ then partialPartitionFn bk g x else 0) ∂cmMeasure d n) ≤
      a * Real.exp (-c_tr * (n : ℝ)) :=
    (div_le_iff₀ ha_pos).mp (by linarith) |>.trans_eq (mul_comm _ _)
  have herr23 : (∫ g, (if g ∈ Eᶜ then partialLocalSecondMoment bk B g x else 0) ∂cmMeasure d n) +
      (∫ g, (if g ∈ E then (partialPartitionFn bk g x) ^ 2 -
        partialLocalSecondMoment bk B g x else 0) ∂cmMeasure d n) ≤
      a ^ 2 * Real.exp (-c_tr * (n : ℝ)) := by
    have hsum : ((∫ g, (if g ∈ Eᶜ then partialLocalSecondMoment bk B g x else 0) ∂cmMeasure d n) +
        (∫ g, (if g ∈ E then (partialPartitionFn bk g x) ^ 2 -
          partialLocalSecondMoment bk B g x else 0) ∂cmMeasure d n)) / a ^ 2 ≤
        Real.exp (-c_tr * (n : ℝ)) := by rw [add_div]; linarith
    exact ((div_le_iff₀ (pow_pos ha_pos 2)).mp hsum).trans_eq (mul_comm _ _)
  have herr3 : (∫ g, (if g ∈ E then (partialPartitionFn bk g x) ^ 2 -
      partialLocalSecondMoment bk B g x else 0) ∂cmMeasure d n) ≤
      a ^ 2 * Real.exp (-c_tr * (n : ℝ)) :=
    ((div_le_iff₀ (pow_pos ha_pos 2)).mp (by linarith)).trans_eq (mul_comm _ _)
  -- Helper: bound the norm of a complex `cmMeasure` integral by a real `cmMeasure` integral.
  have hnorm_int : ∀ (fC : RegPairing d n → ℂ) (fR : RegPairing d n → ℝ),
      (∀ g, SimpleGraph.IsPairing g → ‖fC g‖ ≤ fR g) →
      ‖∫ g, fC g ∂cmMeasure d n‖ ≤ ∫ g, fR g ∂cmMeasure d n := fun fC fR hle => by
    rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ => ?_)
    rw [Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg,
      smul_eq_mul]
    by_cases hg : SimpleGraph.IsPairing g
    · exact mul_le_mul_of_nonneg_left (hle g hg) measureReal_nonneg
    · simp [cmMeasure_real_singleton_eq_zero_of_not_pairing_gta hg]
  intro z hz w hw
  have ha_z : a ≤ M_a * ‖cmFirstMoment d n bk z‖ := ha_ratio z hz
  have ha_w : a ≤ M_a * ‖cmFirstMoment d n bk w‖ := ha_ratio w hw
  have ha2_zw : a ^ 2 ≤ M_a ^ 2 * ‖cmFirstMoment d n bk z * cmFirstMoment d n bk w‖ := by
    rw [norm_mul, sq, sq]
    calc a * a ≤ (M_a * ‖cmFirstMoment d n bk z‖) * (M_a * ‖cmFirstMoment d n bk w‖) :=
          mul_le_mul ha_z ha_w ha_pos.le (by positivity)
      _ = M_a * M_a * (‖cmFirstMoment d n bk z‖ * ‖cmFirstMoment d n bk w‖) := by ring
  -- Bound 1: first moment truncation error.
  have h1 : ‖(∫ g, truncatedPartitionFn bk E g z ∂cmMeasure d n) - cmFirstMoment d n bk z‖ ≤
      M_a * Real.exp (-(c_tr - 2 * δ) * (n : ℝ)) * ‖cmFirstMoment d n bk z‖ := by
    rw [cmFirstMoment, ← integral_sub Integrable.of_finite Integrable.of_finite]
    have hbd := hnorm_int
      (fun g => truncatedPartitionFn bk E g z - normPartitionFnPairing bk g z)
      (fun g => Real.exp (δ * (n : ℝ)) * (if g ∈ Eᶜ then partialPartitionFn bk g x else 0))
      (fun g hg => by
        by_cases hE : g ∈ E
        · have hnot : g ∉ Eᶜ := fun h => h hE
          simp [truncatedPartitionFn, hE, hnot]
        · have hmem : g ∈ Eᶜ := hE
          simp only [truncatedPartitionFn, hE, hmem, ↓reduceIte, zero_sub, norm_neg,
            normPartitionFnPairing, partialPartitionFn, Finset.mul_sum]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
          rw [mul_comm]; exact hwt z hz g hg σ)
    rw [integral_const_mul] at hbd
    calc ‖∫ g, (truncatedPartitionFn bk E g z - normPartitionFnPairing bk g z) ∂cmMeasure d n‖
        ≤ Real.exp (δ * (n : ℝ)) *
            ∫ g, (if g ∈ Eᶜ then partialPartitionFn bk g x else 0) ∂cmMeasure d n := hbd
      _ ≤ Real.exp (δ * (n : ℝ)) * (a * Real.exp (-c_tr * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left herr1 (Real.exp_pos _).le
      _ = a * Real.exp (-(c_tr - δ) * (n : ℝ)) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      _ ≤ (M_a * ‖cmFirstMoment d n bk z‖) * Real.exp (-(c_tr - 2 * δ) * (n : ℝ)) :=
          mul_le_mul ha_z (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le (by positivity)
      _ = M_a * Real.exp (-(c_tr - 2 * δ) * (n : ℝ)) * ‖cmFirstMoment d n bk z‖ := by ring
  -- Pointwise bounds for off-box and on-box complex paired sums.
  have hoff_pt : ∀ g : RegPairing d n, SimpleGraph.IsPairing g →
      ‖normPartitionFnPairing bk g z * normPartitionFnPairing bk g w -
          localSecondMomentPairing bk B g z w‖ ≤
        Real.exp (2 * δ * (n : ℝ)) *
          ((partialPartitionFn bk g x) ^ 2 - partialLocalSecondMoment bk B g x) := fun g hg => by
    have hdiff : normPartitionFnPairing bk g z * normPartitionFnPairing bk g w -
          localSecondMomentPairing bk B g z w =
        ∑ p ∈ Finset.univ.filter (fun p : (Fin n → Ω) × (Fin n → Ω) =>
            ¬ empiricalOverlap p.1 p.2 ∈ B),
          normConfigWeightPairing bk g z p.1 * normConfigWeightPairing bk g w p.2 := by
      have htot : normPartitionFnPairing bk g z * normPartitionFnPairing bk g w =
          ∑ p : (Fin n → Ω) × (Fin n → Ω),
            normConfigWeightPairing bk g z p.1 * normConfigWeightPairing bk g w p.2 := by
        rw [normPartitionFnPairing, normPartitionFnPairing, Finset.sum_mul_sum,
          Fintype.sum_prod_type]
      rw [htot, localSecondMomentPairing, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun p : (Fin n → Ω) × (Fin n → Ω) => empiricalOverlap p.1 p.2 ∈ B)]
      ring
    have hdiffR : (partialPartitionFn bk g x) ^ 2 - partialLocalSecondMoment bk B g x =
        ∑ p ∈ Finset.univ.filter (fun p : (Fin n → Ω) × (Fin n → Ω) =>
            ¬ empiricalOverlap p.1 p.2 ∈ B),
          partialConfigWeight bk g x p.1 * partialConfigWeight bk g x p.2 := by
      have htot : (partialPartitionFn bk g x) ^ 2 =
          ∑ p : (Fin n → Ω) × (Fin n → Ω),
            partialConfigWeight bk g x p.1 * partialConfigWeight bk g x p.2 := by
        rw [sq, partialPartitionFn, Finset.sum_mul_sum, Fintype.sum_prod_type]
      rw [htot, partialLocalSecondMoment, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun p : (Fin n → Ω) × (Fin n → Ω) => empiricalOverlap p.1 p.2 ∈ B)]
      ring
    rw [hdiff, hdiffR, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [norm_mul]
    calc ‖normConfigWeightPairing bk g z p.1‖ * ‖normConfigWeightPairing bk g w p.2‖
        ≤ (partialConfigWeight bk g x p.1 * Real.exp (δ * (n : ℝ))) *
            (partialConfigWeight bk g x p.2 * Real.exp (δ * (n : ℝ))) :=
          mul_le_mul (hwt z hz g hg p.1) (hwt w hw g hg p.2) (norm_nonneg _)
            (mul_nonneg (hk.partialConfigWeight_nonneg g p.1) (Real.exp_pos _).le)
      _ = Real.exp (2 * δ * (n : ℝ)) *
            (partialConfigWeight bk g x p.1 * partialConfigWeight bk g x p.2) := by
          have hexp : Real.exp (δ * (n : ℝ)) * Real.exp (δ * (n : ℝ)) =
              Real.exp (2 * δ * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
          linear_combination (partialConfigWeight bk g x p.1 * partialConfigWeight bk g x p.2) *
            hexp
  have hon_pt : ∀ g : RegPairing d n, SimpleGraph.IsPairing g →
      ‖localSecondMomentPairing bk B g z w‖ ≤
        Real.exp (2 * δ * (n : ℝ)) * partialLocalSecondMoment bk B g x := fun g hg => by
    rw [localSecondMomentPairing, partialLocalSecondMoment, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [norm_mul]
    calc ‖normConfigWeightPairing bk g z p.1‖ * ‖normConfigWeightPairing bk g w p.2‖
        ≤ (partialConfigWeight bk g x p.1 * Real.exp (δ * (n : ℝ))) *
            (partialConfigWeight bk g x p.2 * Real.exp (δ * (n : ℝ))) :=
          mul_le_mul (hwt z hz g hg p.1) (hwt w hw g hg p.2) (norm_nonneg _)
            (mul_nonneg (hk.partialConfigWeight_nonneg g p.1) (Real.exp_pos _).le)
      _ = Real.exp (2 * δ * (n : ℝ)) *
            (partialConfigWeight bk g x p.1 * partialConfigWeight bk g x p.2) := by
          have hexp : Real.exp (δ * (n : ℝ)) * Real.exp (δ * (n : ℝ)) =
              Real.exp (2 * δ * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
          linear_combination (partialConfigWeight bk g x p.1 * partialConfigWeight bk g x p.2) *
            hexp
  -- Bound 2: second-moment truncation error.
  have h2 : ‖(∫ g, truncatedPartitionFn bk E g z * truncatedPartitionFn bk E g w ∂cmMeasure d n) -
        cmLocalSecondMoment d n bk B z w‖ ≤
      M_a ^ 2 * Real.exp (-(c_tr - 2 * δ) * (n : ℝ)) *
        ‖cmFirstMoment d n bk z * cmFirstMoment d n bk w‖ := by
    rw [cmLocalSecondMoment, ← integral_sub Integrable.of_finite Integrable.of_finite]
    have hbd := hnorm_int
      (fun g => truncatedPartitionFn bk E g z * truncatedPartitionFn bk E g w -
        localSecondMomentPairing bk B g z w)
      (fun g => Real.exp (2 * δ * (n : ℝ)) *
        ((if g ∈ Eᶜ then partialLocalSecondMoment bk B g x else 0) +
         (if g ∈ E then (partialPartitionFn bk g x) ^ 2 -
           partialLocalSecondMoment bk B g x else 0)))
      (fun g hg => by
        by_cases hE : g ∈ E
        · have hnot : g ∉ Eᶜ := fun h => h hE
          simp only [truncatedPartitionFn, hE, hnot, ↓reduceIte, zero_add]
          exact hoff_pt g hg
        · have hmem : g ∈ Eᶜ := hE
          simp only [truncatedPartitionFn, hE, hmem, ↓reduceIte, mul_zero, zero_sub, norm_neg,
            add_zero]
          exact hon_pt g hg)
    rw [integral_const_mul, integral_add Integrable.of_finite Integrable.of_finite] at hbd
    calc ‖∫ g, (truncatedPartitionFn bk E g z * truncatedPartitionFn bk E g w -
            localSecondMomentPairing bk B g z w) ∂cmMeasure d n‖
        ≤ Real.exp (2 * δ * (n : ℝ)) *
            ((∫ g, (if g ∈ Eᶜ then partialLocalSecondMoment bk B g x else 0) ∂cmMeasure d n) +
             (∫ g, (if g ∈ E then (partialPartitionFn bk g x) ^ 2 -
               partialLocalSecondMoment bk B g x else 0) ∂cmMeasure d n)) := hbd
      _ ≤ Real.exp (2 * δ * (n : ℝ)) * (a ^ 2 * Real.exp (-c_tr * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left herr23 (Real.exp_pos _).le
      _ = a ^ 2 * Real.exp (-(c_tr - 2 * δ) * (n : ℝ)) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      _ ≤ (M_a ^ 2 * ‖cmFirstMoment d n bk z * cmFirstMoment d n bk w‖) *
            Real.exp (-(c_tr - 2 * δ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right ha2_zw (Real.exp_pos _).le
      _ = M_a ^ 2 * Real.exp (-(c_tr - 2 * δ) * (n : ℝ)) *
            ‖cmFirstMoment d n bk z * cmFirstMoment d n bk w‖ := by ring
  -- Bound 3: restricted off-box second moment on `E`.
  have h3 : ‖∫ g, (if g ∈ E then
        normPartitionFnPairing bk g z * normPartitionFnPairing bk g w -
          localSecondMomentPairing bk B g z w else 0) ∂cmMeasure d n‖ ≤
      M_a ^ 2 * Real.exp (-(c_tr - 2 * δ) * (n : ℝ)) *
        ‖cmFirstMoment d n bk z * cmFirstMoment d n bk w‖ := by
    have hbd := hnorm_int
      (fun g => if g ∈ E then
        normPartitionFnPairing bk g z * normPartitionFnPairing bk g w -
          localSecondMomentPairing bk B g z w else 0)
      (fun g => Real.exp (2 * δ * (n : ℝ)) *
        (if g ∈ E then (partialPartitionFn bk g x) ^ 2 -
          partialLocalSecondMoment bk B g x else 0))
      (fun g hg => by
        by_cases hE : g ∈ E
        · simp only [hE, ↓reduceIte]; exact hoff_pt g hg
        · simp [hE])
    rw [integral_const_mul] at hbd
    calc ‖∫ g, (if g ∈ E then
            normPartitionFnPairing bk g z * normPartitionFnPairing bk g w -
              localSecondMomentPairing bk B g z w else 0) ∂cmMeasure d n‖
        ≤ Real.exp (2 * δ * (n : ℝ)) *
            ∫ g, (if g ∈ E then (partialPartitionFn bk g x) ^ 2 -
              partialLocalSecondMoment bk B g x else 0) ∂cmMeasure d n := hbd
      _ ≤ Real.exp (2 * δ * (n : ℝ)) * (a ^ 2 * Real.exp (-c_tr * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left herr3 (Real.exp_pos _).le
      _ = a ^ 2 * Real.exp (-(c_tr - 2 * δ) * (n : ℝ)) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      _ ≤ (M_a ^ 2 * ‖cmFirstMoment d n bk z * cmFirstMoment d n bk w‖) *
            Real.exp (-(c_tr - 2 * δ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right ha2_zw (Real.exp_pos _).le
      _ = M_a ^ 2 * Real.exp (-(c_tr - 2 * δ) * (n : ℝ)) *
            ‖cmFirstMoment d n bk z * cmFirstMoment d n bk w‖ := by ring
  exact ⟨h1, h2, h3⟩

/-- Generic product weight-perturbation lemma on a full `d`-regular pairing `g`:
entrywise bounds `‖π_z(a)‖ ≤ π_x(a) e^{δ_v}` and `‖M_z(a, b)‖ ≤ M_x(a, b) e^{δ_e}` imply
`‖w_g(σ, z)‖ ≤ w_g(σ, x) e^{(δ_v + (d/2) δ_e) n}`. -/
theorem normConfigWeightPairing_le_of_entrywise_ratio {d n : ℕ} {Ω : Type*} [Fintype Ω]
    {bk : BetheKernel Ω} {x : ℝ} (hk : SafeBetheKernel bk x) {g : RegPairing d n}
    (hg : SimpleGraph.IsPairing g) {z : ℂ} {δ_v δ_e : ℝ}
    (hπ : ∀ a : Ω, ‖bk.π z a‖ ≤ (bk.π (x : ℂ) a).re * Real.exp δ_v)
    (hM : ∀ a b : Ω, ‖bk.M z a b‖ ≤ (bk.M (x : ℂ) a b).re * Real.exp δ_e) (σ : Fin n → Ω) :
    ‖normConfigWeightPairing bk g z σ‖ ≤
      partialConfigWeight bk g x σ * Real.exp ((δ_v + ((d : ℝ) / 2) * δ_e) * (n : ℝ)) := by
  have hv : ‖∏ v : Fin n, bk.π z (σ v)‖ ≤
      (∏ v : Fin n, (bk.π (x : ℂ) (σ v)).re) * Real.exp (δ_v * (n : ℝ)) := by
    rw [norm_prod]
    calc ∏ v : Fin n, ‖bk.π z (σ v)‖
        ≤ ∏ v : Fin n, ((bk.π (x : ℂ) (σ v)).re * Real.exp δ_v) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun v _ => hπ (σ v))
      _ = (∏ v : Fin n, (bk.π (x : ℂ) (σ v)).re) * (Real.exp δ_v) ^ n := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = (∏ v : Fin n, (bk.π (x : ℂ) (σ v)).re) * Real.exp (δ_v * (n : ℝ)) := by
          rw [← Real.exp_nat_mul]; congr 2; ring
  have hcardE : (#(pairingEdges g) : ℝ) = ((d : ℝ) / 2) * (n : ℝ) := by
    have h2 := two_mul_card_pairingEdges hg
    simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul] at h2
    have h2R : (2 : ℝ) * (#(pairingEdges g) : ℝ) = (n : ℝ) * (d : ℝ) := by exact_mod_cast h2
    linarith
  have he : ‖∏ e ∈ pairingEdges g,
        Sym2.lift ⟨fun u v : RegHalfEdge d n => bk.M z (σ u.1) (σ v.1),
          fun _ _ => bk.M_symm z _ _⟩ e‖ ≤
      partialEdgeWeight bk g x σ * Real.exp ((((d : ℝ) / 2) * δ_e) * (n : ℝ)) := by
    rw [norm_prod, partialEdgeWeight, partialPairingEdges_eq_pairingEdges hg]
    calc ∏ e ∈ pairingEdges g,
            ‖Sym2.lift ⟨fun u v : RegHalfEdge d n => bk.M z (σ u.1) (σ v.1),
              fun _ _ => bk.M_symm z _ _⟩ e‖
        ≤ ∏ e ∈ pairingEdges g,
            (Sym2.lift ⟨fun u v : RegHalfEdge d n => (bk.M (x : ℂ) (σ u.1) (σ v.1)).re,
              fun _ _ => hk.M_symm _ _⟩ e * Real.exp δ_e) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun e _ => by
            induction e using Sym2.ind with | _ u v => exact hM (σ u.1) (σ v.1)
      _ = (∏ e ∈ pairingEdges g,
            Sym2.lift ⟨fun u v : RegHalfEdge d n => (bk.M (x : ℂ) (σ u.1) (σ v.1)).re,
              fun _ _ => hk.M_symm _ _⟩ e) * (Real.exp δ_e) ^ #(pairingEdges g) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ = (∏ e ∈ pairingEdges g,
            Sym2.lift ⟨fun u v : RegHalfEdge d n => (bk.M (x : ℂ) (σ u.1) (σ v.1)).re,
              fun _ _ => hk.M_symm _ _⟩ e) * Real.exp ((((d : ℝ) / 2) * δ_e) * (n : ℝ)) := by
          rw [← Real.exp_nat_mul, hcardE]; congr 2; ring
  rw [normConfigWeightPairing, norm_mul, partialConfigWeight]
  calc ‖∏ v : Fin n, bk.π z (σ v)‖ *
        ‖∏ e ∈ pairingEdges g,
          Sym2.lift ⟨fun u v : RegHalfEdge d n => bk.M z (σ u.1) (σ v.1),
            fun _ _ => bk.M_symm z _ _⟩ e‖
      ≤ ((∏ v : Fin n, (bk.π (x : ℂ) (σ v)).re) * Real.exp (δ_v * (n : ℝ))) *
          (partialEdgeWeight bk g x σ * Real.exp ((((d : ℝ) / 2) * δ_e) * (n : ℝ))) :=
        mul_le_mul hv he (norm_nonneg _)
          (mul_nonneg (Finset.prod_nonneg fun v _ => hk.π_nonneg (σ v)) (Real.exp_pos _).le)
    _ = ((∏ v : Fin n, (bk.π (x : ℂ) (σ v)).re) * partialEdgeWeight bk g x σ) *
          Real.exp ((δ_v + ((d : ℝ) / 2) * δ_e) * (n : ℝ)) := by
        have hexp : Real.exp (δ_v * (n : ℝ)) * Real.exp ((((d : ℝ) / 2) * δ_e) * (n : ℝ)) =
            Real.exp ((δ_v + ((d : ℝ) / 2) * δ_e) * (n : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
        linear_combination ((∏ v : Fin n, (bk.π (x : ℂ) (σ v)).re) * partialEdgeWeight bk g x σ) *
          hexp

/-- Weight perturbation bound for the hardcore kernel around `α ∈ (0, 1/2)`. -/
theorem weight_perturbation_hardcore (d : ℕ) {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) :
    ∃ r_α C_α : ℝ, 0 < r_α ∧ 0 < C_α ∧
      ∀ z ∈ Metric.ball (α : ℂ) r_α, ∀ {n : ℕ} (g : RegPairing d n),
        SimpleGraph.IsPairing g → ∀ σ : Fin n → Bool,
          ‖normConfigWeightPairing (hardcoreKernel d) g z σ‖ ≤
            partialConfigWeight (hardcoreKernel d) g α σ *
              Real.exp (C_α * ‖z - (α : ℂ)‖ * (n : ℝ)) := by
  have h1α : 0 < 1 - α := by linarith
  have h12α : 0 < 1 - 2 * α := by linarith
  let r_α : ℝ := (1 / 2) * min α (1 - 2 * α)
  have hr_α : 0 < r_α := by positivity
  let c_v : ℝ := max (1 / α) (1 / (1 - α))
  let c_e : ℝ := 2 / (1 - 2 * α) + 4 / (1 - α)
  let C_α : ℝ := c_v + ((d : ℝ) / 2) * c_e
  have hC_α : 0 < C_α := by
    have hcv : 0 < c_v := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have hce : 0 < c_e := by positivity
    positivity
  refine ⟨r_α, C_α, hr_α, hC_α, fun z hz n g hg σ => ?_⟩
  have hk := safeBetheKernel_hardcore d hα hα2
  have hdist : ‖z - (α : ℂ)‖ < r_α := by simpa [Metric.mem_ball, Complex.dist_eq] using hz
  have hlt_α : ‖z - (α : ℂ)‖ < α / 2 := hdist.trans_le (by
    have := min_le_left α (1 - 2 * α); dsimp only [r_α]; linarith)
  have hlt_12α : ‖z - (α : ℂ)‖ < (1 - 2 * α) / 2 := hdist.trans_le (by
    have := min_le_right α (1 - 2 * α); dsimp only [r_α]; linarith)
  have hlt_1α : ‖z - (α : ℂ)‖ < (1 - α) / 2 := by linarith
  have hnorm_z_gt : α / 2 < ‖z‖ := by
    have htri := norm_sub_norm_le (α : ℂ) z
    rw [Complex.norm_real, Real.norm_of_nonneg hα.le, norm_sub_rev] at htri
    linarith
  have hz_ne : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hnorm_1z_gt : (1 - α) / 2 < ‖(1 : ℂ) - z‖ := by
    have htri := norm_sub_norm_le ((1 - α : ℝ) : ℂ) ((1 : ℂ) - z)
    rw [Complex.norm_real, Real.norm_of_nonneg h1α.le,
      show ((1 - α : ℝ) : ℂ) - ((1 : ℂ) - z) = z - (α : ℂ) by push_cast; ring] at htri
    linarith
  have h1z_pos : 0 < ‖(1 : ℂ) - z‖ := by linarith
  have hinv_1z : (1 - α) / ‖(1 : ℂ) - z‖ ≤ Real.exp ((2 / (1 - α)) * ‖z - (α : ℂ)‖) := by
    have hnum : (1 - α) - ‖(1 : ℂ) - z‖ ≤ ‖z - (α : ℂ)‖ := by
      have htri := norm_sub_norm_le ((1 - α : ℝ) : ℂ) ((1 : ℂ) - z)
      rw [Complex.norm_real, Real.norm_of_nonneg h1α.le,
        show ((1 - α : ℝ) : ℂ) - ((1 : ℂ) - z) = z - (α : ℂ) by push_cast; ring] at htri
      exact htri
    calc (1 - α) / ‖(1 : ℂ) - z‖
        = 1 + ((1 - α) - ‖(1 : ℂ) - z‖) / ‖(1 : ℂ) - z‖ := by field_simp [h1z_pos.ne']; ring
      _ ≤ 1 + ‖z - (α : ℂ)‖ / ((1 - α) / 2) := by
          have h1 : ((1 - α) - ‖(1 : ℂ) - z‖) / ‖(1 : ℂ) - z‖ ≤
              ‖z - (α : ℂ)‖ / ((1 - α) / 2) := by
            by_cases hneg : (1 - α) - ‖(1 : ℂ) - z‖ ≤ 0
            · exact (div_nonpos_of_nonpos_of_nonneg hneg h1z_pos.le).trans (by positivity)
            · push Not at hneg
              exact (div_le_div_of_nonneg_right hnum h1z_pos.le).trans
                (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hnorm_1z_gt.le)
          linarith
      _ = 1 + (2 / (1 - α)) * ‖z - (α : ℂ)‖ := by field_simp [h1α.ne']
      _ ≤ Real.exp ((2 / (1 - α)) * ‖z - (α : ℂ)‖) := by
          linarith [Real.add_one_le_exp ((2 / (1 - α)) * ‖z - (α : ℂ)‖)]
  have hπ_bd : ∀ a : Bool, ‖(hardcoreKernel d).π z a‖ ≤
      ((hardcoreKernel d).π (α : ℂ) a).re * Real.exp (c_v * ‖z - (α : ℂ)‖) := fun a => by
    cases a
    · simp only [hardcoreKernel_π_false, Complex.sub_re, Complex.one_re, Complex.ofReal_re]
      have htri : ‖(1 : ℂ) - z‖ ≤ (1 - α) + ‖z - (α : ℂ)‖ := by
        calc ‖(1 : ℂ) - z‖ = ‖((1 - α : ℝ) : ℂ) - (z - (α : ℂ))‖ := by congr 1; push_cast; ring
          _ ≤ ‖((1 - α : ℝ) : ℂ)‖ + ‖z - (α : ℂ)‖ := norm_sub_le _ _
          _ = (1 - α) + ‖z - (α : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg h1α.le]
      have hle : 1 / (1 - α) ≤ c_v := le_max_right _ _
      calc ‖(1 : ℂ) - z‖ ≤ (1 - α) * (1 + (1 / (1 - α)) * ‖z - (α : ℂ)‖) := by
            have : (1 - α) * (1 + (1 / (1 - α)) * ‖z - (α : ℂ)‖) = (1 - α) + ‖z - (α : ℂ)‖ := by
              field_simp [h1α.ne']
            linarith
        _ ≤ (1 - α) * Real.exp ((1 / (1 - α)) * ‖z - (α : ℂ)‖) :=
            mul_le_mul_of_nonneg_left
              (by linarith [Real.add_one_le_exp ((1 / (1 - α)) * ‖z - (α : ℂ)‖)])
              h1α.le
        _ ≤ (1 - α) * Real.exp (c_v * ‖z - (α : ℂ)‖) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_right hle (norm_nonneg _))) h1α.le
    · simp only [hardcoreKernel_π_true, Complex.ofReal_re]
      have htri : ‖z‖ ≤ α + ‖z - (α : ℂ)‖ := by
        calc ‖z‖ = ‖(α : ℂ) + (z - (α : ℂ))‖ := by congr 1; ring
          _ ≤ ‖(α : ℂ)‖ + ‖z - (α : ℂ)‖ := norm_add_le _ _
          _ = α + ‖z - (α : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hα.le]
      have hle : 1 / α ≤ c_v := le_max_left _ _
      calc ‖z‖ ≤ α * (1 + (1 / α) * ‖z - (α : ℂ)‖) := by
            have : α * (1 + (1 / α) * ‖z - (α : ℂ)‖) = α + ‖z - (α : ℂ)‖ := by
              field_simp [hα.ne']
            linarith
        _ ≤ α * Real.exp ((1 / α) * ‖z - (α : ℂ)‖) :=
            mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ((1 / α) * ‖z - (α : ℂ)‖)])
              hα.le
        _ ≤ α * Real.exp (c_v * ‖z - (α : ℂ)‖) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_right hle (norm_nonneg _))) hα.le
  have hM_bd : ∀ a b : Bool, ‖(hardcoreKernel d).M z a b‖ ≤
      ((hardcoreKernel d).M (α : ℂ) a b).re * Real.exp (c_e * ‖z - (α : ℂ)‖) := fun a b => by
    have hce_ge : 2 / (1 - α) ≤ c_e := by
      have h1 : 0 ≤ 2 / (1 - 2 * α) := by positivity
      have h2 : 2 / (1 - α) ≤ 4 / (1 - α) := div_le_div_of_nonneg_right (by norm_num) h1α.le
      dsimp only [c_e]; linarith
    cases a <;> cases b
    · -- (false, false)
      have hMf : ((hardcoreKernel d).M (α : ℂ) false false).re = (1 - 2 * α) / (1 - α) ^ 2 := by
        rw [BetheKernel.M, hardcoreKernel_π_false]
        dsimp only [hardcoreKernel]
        rw [show (1 : ℂ) - 2 * (α : ℂ) = ((1 - 2 * α : ℝ) : ℂ) by push_cast; rfl,
          show (1 : ℂ) - (α : ℂ) = ((1 - α : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re, sq]
      rw [hMf]
      have hnum : ‖(1 : ℂ) - 2 * z‖ ≤
          (1 - 2 * α) * Real.exp ((2 / (1 - 2 * α)) * ‖z - (α : ℂ)‖) := by
        have htri : ‖(1 : ℂ) - 2 * z‖ ≤ (1 - 2 * α) + 2 * ‖z - (α : ℂ)‖ := by
          calc ‖(1 : ℂ) - 2 * z‖ = ‖((1 - 2 * α : ℝ) : ℂ) - (2 : ℂ) * (z - (α : ℂ))‖ := by
                congr 1; push_cast; ring
            _ ≤ ‖((1 - 2 * α : ℝ) : ℂ)‖ + ‖(2 : ℂ) * (z - (α : ℂ))‖ := norm_sub_le _ _
            _ = (1 - 2 * α) + 2 * ‖z - (α : ℂ)‖ := by
                rw [Complex.norm_real, Real.norm_of_nonneg h12α.le, norm_mul,
                  show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
                  Real.norm_of_nonneg (by norm_num)]
        calc ‖(1 : ℂ) - 2 * z‖
            ≤ (1 - 2 * α) * (1 + (2 / (1 - 2 * α)) * ‖z - (α : ℂ)‖) := by
              have : (1 - 2 * α) * (1 + (2 / (1 - 2 * α)) * ‖z - (α : ℂ)‖) =
                  (1 - 2 * α) + 2 * ‖z - (α : ℂ)‖ := by field_simp [h12α.ne']
              linarith
          _ ≤ (1 - 2 * α) * Real.exp ((2 / (1 - 2 * α)) * ‖z - (α : ℂ)‖) :=
              mul_le_mul_of_nonneg_left
                (by linarith [Real.add_one_le_exp ((2 / (1 - 2 * α)) * ‖z - (α : ℂ)‖)]) h12α.le
      have hsq : ((1 - α) / ‖(1 : ℂ) - z‖) ^ 2 ≤ Real.exp ((4 / (1 - α)) * ‖z - (α : ℂ)‖) := by
        calc ((1 - α) / ‖(1 : ℂ) - z‖) ^ 2
            ≤ (Real.exp ((2 / (1 - α)) * ‖z - (α : ℂ)‖)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hinv_1z 2
          _ = Real.exp ((4 / (1 - α)) * ‖z - (α : ℂ)‖) := by
              rw [sq, ← Real.exp_add]; congr 1; ring
      have heq : ‖(hardcoreKernel d).M z false false‖ =
          ‖(1 : ℂ) - 2 * z‖ / ‖(1 : ℂ) - z‖ ^ 2 := by
        rw [BetheKernel.M, hardcoreKernel_π_false]
        dsimp only [hardcoreKernel]
        rw [norm_div, norm_mul, sq]
      rw [heq]
      calc ‖(1 : ℂ) - 2 * z‖ / ‖(1 : ℂ) - z‖ ^ 2
          = (‖(1 : ℂ) - 2 * z‖ / (1 - α) ^ 2) * ((1 - α) / ‖(1 : ℂ) - z‖) ^ 2 := by
            field_simp [h1α.ne', h1z_pos.ne']
        _ ≤ (((1 - 2 * α) * Real.exp ((2 / (1 - 2 * α)) * ‖z - (α : ℂ)‖)) / (1 - α) ^ 2) *
              Real.exp ((4 / (1 - α)) * ‖z - (α : ℂ)‖) :=
            mul_le_mul (div_le_div_of_nonneg_right hnum (sq_nonneg _)) hsq (by positivity)
              (by positivity)
        _ = (1 - 2 * α) / (1 - α) ^ 2 * Real.exp (c_e * ‖z - (α : ℂ)‖) := by
            have hexp : Real.exp ((2 / (1 - 2 * α)) * ‖z - (α : ℂ)‖) *
                Real.exp ((4 / (1 - α)) * ‖z - (α : ℂ)‖) = Real.exp (c_e * ‖z - (α : ℂ)‖) := by
              rw [← Real.exp_add]; congr 1; dsimp only [c_e]; ring
            calc ((1 - 2 * α) * Real.exp ((2 / (1 - 2 * α)) * ‖z - (α : ℂ)‖)) / (1 - α) ^ 2 *
                  Real.exp ((4 / (1 - α)) * ‖z - (α : ℂ)‖)
                = (1 - 2 * α) / (1 - α) ^ 2 *
                    (Real.exp ((2 / (1 - 2 * α)) * ‖z - (α : ℂ)‖) *
                      Real.exp ((4 / (1 - α)) * ‖z - (α : ℂ)‖)) := by ring
              _ = (1 - 2 * α) / (1 - α) ^ 2 * Real.exp (c_e * ‖z - (α : ℂ)‖) := by rw [hexp]
    · -- (false, true)
      have hMft : ((hardcoreKernel d).M (α : ℂ) false true).re = 1 / (1 - α) := by
        rw [BetheKernel.M, hardcoreKernel_π_false, hardcoreKernel_π_true]
        dsimp only [hardcoreKernel]
        rw [show (1 : ℂ) - (α : ℂ) = ((1 - α : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
        field_simp [hα.ne', h1α.ne']
      rw [hMft]
      have heq : ‖(hardcoreKernel d).M z false true‖ = 1 / ‖(1 : ℂ) - z‖ := by
        rw [BetheKernel.M, hardcoreKernel_π_false, hardcoreKernel_π_true]
        dsimp only [hardcoreKernel]
        rw [norm_div, norm_mul]
        field_simp [(norm_pos_iff.mpr hz_ne).ne', h1z_pos.ne']
      rw [heq]
      calc 1 / ‖(1 : ℂ) - z‖
          = (1 / (1 - α)) * ((1 - α) / ‖(1 : ℂ) - z‖) := by field_simp [h1α.ne', h1z_pos.ne']
        _ ≤ (1 / (1 - α)) * Real.exp ((2 / (1 - α)) * ‖z - (α : ℂ)‖) :=
            mul_le_mul_of_nonneg_left hinv_1z (by positivity)
        _ ≤ (1 / (1 - α)) * Real.exp (c_e * ‖z - (α : ℂ)‖) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_right hce_ge (norm_nonneg _))) (by positivity)
    · -- (true, false)
      have hMtf : ((hardcoreKernel d).M (α : ℂ) true false).re = 1 / (1 - α) := by
        rw [BetheKernel.M, hardcoreKernel_π_false, hardcoreKernel_π_true]
        dsimp only [hardcoreKernel]
        rw [show (1 : ℂ) - (α : ℂ) = ((1 - α : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
        field_simp [hα.ne', h1α.ne']
      rw [hMtf]
      have heq : ‖(hardcoreKernel d).M z true false‖ = 1 / ‖(1 : ℂ) - z‖ := by
        rw [BetheKernel.M, hardcoreKernel_π_false, hardcoreKernel_π_true]
        dsimp only [hardcoreKernel]
        rw [norm_div, norm_mul]
        field_simp [(norm_pos_iff.mpr hz_ne).ne', h1z_pos.ne']
      rw [heq]
      calc 1 / ‖(1 : ℂ) - z‖
          = (1 / (1 - α)) * ((1 - α) / ‖(1 : ℂ) - z‖) := by field_simp [h1α.ne', h1z_pos.ne']
        _ ≤ (1 / (1 - α)) * Real.exp ((2 / (1 - α)) * ‖z - (α : ℂ)‖) :=
            mul_le_mul_of_nonneg_left hinv_1z (by positivity)
        _ ≤ (1 / (1 - α)) * Real.exp (c_e * ‖z - (α : ℂ)‖) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_right hce_ge (norm_nonneg _))) (by positivity)
    · -- (true, true)
      simp [BetheKernel.M, hardcoreKernel]
  have hmain := normConfigWeightPairing_le_of_entrywise_ratio hk hg hπ_bd hM_bd σ
  exact hmain.trans_eq (by congr 2; dsimp only [C_α]; ring)

/-- Weight perturbation bound for the Potts kernel around any positive `β ∈ (0, 1]` (`q ≥ 2`). -/
theorem weight_perturbation_potts_pos (d : ℕ) {q : ℕ} (hq : 2 ≤ q) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ∃ r_β C_β : ℝ, 0 < r_β ∧ 0 ≤ C_β ∧
      ∀ z ∈ Metric.ball (β : ℂ) r_β, ∀ {n : ℕ} (g : RegPairing d n),
        SimpleGraph.IsPairing g → ∀ σ : Fin n → Fin q,
          ‖normConfigWeightPairing (pottsKernel d q) g z σ‖ ≤
            partialConfigWeight (pottsKernel d q) g β σ *
              Real.exp (C_β * ‖z - (β : ℂ)‖ * (n : ℝ)) := by
  refine ⟨β / 2, (3 * (d : ℝ)) / (2 * β), by positivity, by positivity, fun z hz n g hg σ => ?_⟩
  have hk := safeBetheKernel_potts d hq hβ0 hβ1
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hdenR : (0 : ℝ) < (q : ℝ) - 1 + β := by linarith
  have hdist : ‖z - (β : ℂ)‖ < β / 2 := by simpa [Metric.mem_ball, Complex.dist_eq] using hz
  have hnorm_den_gt : ((q : ℝ) - 1 + β) / 2 < ‖(q : ℂ) - 1 + z‖ := by
    have htri := norm_sub_norm_le (((q : ℝ) - 1 + β : ℝ) : ℂ) ((q : ℂ) - 1 + z)
    rw [Complex.norm_real, Real.norm_of_nonneg hdenR.le,
      show (((q : ℝ) - 1 + β : ℝ) : ℂ) - ((q : ℂ) - 1 + z) = -(z - (β : ℂ)) by push_cast; ring,
      norm_neg] at htri
    linarith
  have hden_pos : 0 < ‖(q : ℂ) - 1 + z‖ := by linarith
  have hden_ne : (q : ℂ) - 1 + z ≠ 0 := norm_pos_iff.mp hden_pos
  have hdenβ_ne : (q : ℂ) - 1 + (β : ℂ) ≠ 0 := by exact_mod_cast hdenR.ne'
  have hden_rat : ((q : ℝ) - 1 + β) / ‖(q : ℂ) - 1 + z‖ ≤
      Real.exp ((2 / β) * ‖z - (β : ℂ)‖) := by
    have hnum : ((q : ℝ) - 1 + β) - ‖(q : ℂ) - 1 + z‖ ≤ ‖z - (β : ℂ)‖ := by
      have htri := norm_sub_norm_le (((q : ℝ) - 1 + β : ℝ) : ℂ) ((q : ℂ) - 1 + z)
      rw [Complex.norm_real, Real.norm_of_nonneg hdenR.le,
        show (((q : ℝ) - 1 + β : ℝ) : ℂ) - ((q : ℂ) - 1 + z) = -(z - (β : ℂ)) by push_cast; ring,
        norm_neg] at htri
      exact htri
    have hhalf_ge : β / 2 ≤ ((q : ℝ) - 1 + β) / 2 := by linarith
    calc ((q : ℝ) - 1 + β) / ‖(q : ℂ) - 1 + z‖
        = 1 + (((q : ℝ) - 1 + β) - ‖(q : ℂ) - 1 + z‖) / ‖(q : ℂ) - 1 + z‖ := by
          field_simp [hden_pos.ne']; ring
      _ ≤ 1 + ‖z - (β : ℂ)‖ / (β / 2) := by
          have h1 : (((q : ℝ) - 1 + β) - ‖(q : ℂ) - 1 + z‖) / ‖(q : ℂ) - 1 + z‖ ≤
              ‖z - (β : ℂ)‖ / (β / 2) := by
            by_cases hneg : ((q : ℝ) - 1 + β) - ‖(q : ℂ) - 1 + z‖ ≤ 0
            · exact (div_nonpos_of_nonpos_of_nonneg hneg hden_pos.le).trans (by positivity)
            · push Not at hneg
              exact (div_le_div_of_nonneg_right hnum hden_pos.le).trans
                (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
                  (hhalf_ge.trans hnorm_den_gt.le))
          linarith
      _ = 1 + (2 / β) * ‖z - (β : ℂ)‖ := by field_simp [hβ0.ne']
      _ ≤ Real.exp ((2 / β) * ‖z - (β : ℂ)‖) := by
          linarith [Real.add_one_le_exp ((2 / β) * ‖z - (β : ℂ)‖)]
  have hπ_re : ∀ a : Fin q, ((pottsKernel d q).π (β : ℂ) a).re = 1 / (q : ℝ) := fun a => by
    rw [pottsKernel_π d (by omega) hdenβ_ne a,
      show (1 : ℂ) / (q : ℂ) = ((1 / (q : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  have hM_re : ∀ a b : Fin q, ((pottsKernel d q).M (β : ℂ) a b).re =
      (q : ℝ) * (if a = b then β else 1) / ((q : ℝ) - 1 + β) := fun a b => by
    rw [pottsKernel_M d (by omega) hdenβ_ne a b,
      show (q : ℂ) * (if a = b then (β : ℂ) else 1) / ((q : ℂ) - 1 + (β : ℂ)) =
        (((q : ℝ) * (if a = b then β else 1) / ((q : ℝ) - 1 + β) : ℝ) : ℂ) by
        split_ifs <;> push_cast <;> rfl, Complex.ofReal_re]
  have hπ_bd : ∀ a : Fin q, ‖(pottsKernel d q).π z a‖ ≤
      ((pottsKernel d q).π (β : ℂ) a).re * Real.exp 0 := fun a => by
    rw [pottsKernel_π d (by omega) hden_ne a, hπ_re a, Real.exp_zero,
      mul_one, norm_div, norm_one, Complex.norm_natCast]
  have hM_bd : ∀ a b : Fin q, ‖(pottsKernel d q).M z a b‖ ≤
      ((pottsKernel d q).M (β : ℂ) a b).re * Real.exp ((3 / β) * ‖z - (β : ℂ)‖) := fun a b => by
    rw [pottsKernel_M d (by omega) hden_ne a b, hM_re a b]
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte, norm_div, norm_mul, Complex.norm_natCast]
      have hz_rat : ‖z‖ ≤ β * Real.exp ((1 / β) * ‖z - (β : ℂ)‖) := by
        have htri : ‖z‖ ≤ β + ‖z - (β : ℂ)‖ := by
          calc ‖z‖ = ‖(β : ℂ) + (z - (β : ℂ))‖ := by congr 1; ring
            _ ≤ ‖(β : ℂ)‖ + ‖z - (β : ℂ)‖ := norm_add_le _ _
            _ = β + ‖z - (β : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hβ0.le]
        calc ‖z‖ ≤ β * (1 + (1 / β) * ‖z - (β : ℂ)‖) := by
              have : β * (1 + (1 / β) * ‖z - (β : ℂ)‖) = β + ‖z - (β : ℂ)‖ := by
                field_simp [hβ0.ne']
              linarith
          _ ≤ β * Real.exp ((1 / β) * ‖z - (β : ℂ)‖) :=
              mul_le_mul_of_nonneg_left
                (by linarith [Real.add_one_le_exp ((1 / β) * ‖z - (β : ℂ)‖)]) hβ0.le
      calc (q : ℝ) * ‖z‖ / ‖(q : ℂ) - 1 + z‖
          = ((q : ℝ) * ‖z‖ / ((q : ℝ) - 1 + β)) * (((q : ℝ) - 1 + β) / ‖(q : ℂ) - 1 + z‖) := by
            field_simp [hdenR.ne', hden_pos.ne']
        _ ≤ ((q : ℝ) * (β * Real.exp ((1 / β) * ‖z - (β : ℂ)‖)) / ((q : ℝ) - 1 + β)) *
              Real.exp ((2 / β) * ‖z - (β : ℂ)‖) :=
            mul_le_mul (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hz_rat (by linarith)) hdenR.le) hden_rat (by positivity)
              (by positivity)
        _ = (q : ℝ) * β / ((q : ℝ) - 1 + β) * Real.exp ((3 / β) * ‖z - (β : ℂ)‖) := by
            have hexp : Real.exp ((1 / β) * ‖z - (β : ℂ)‖) * Real.exp ((2 / β) * ‖z - (β : ℂ)‖) =
                Real.exp ((3 / β) * ‖z - (β : ℂ)‖) := by rw [← Real.exp_add]; congr 1; ring
            calc (q : ℝ) * (β * Real.exp ((1 / β) * ‖z - (β : ℂ)‖)) / ((q : ℝ) - 1 + β) *
                  Real.exp ((2 / β) * ‖z - (β : ℂ)‖)
                = (q : ℝ) * β / ((q : ℝ) - 1 + β) *
                    (Real.exp ((1 / β) * ‖z - (β : ℂ)‖) * Real.exp ((2 / β) * ‖z - (β : ℂ)‖)) := by
                  ring
              _ = (q : ℝ) * β / ((q : ℝ) - 1 + β) * Real.exp ((3 / β) * ‖z - (β : ℂ)‖) := by
                  rw [hexp]
    · simp only [hab, ↓reduceIte, mul_one, norm_div, Complex.norm_natCast]
      calc (q : ℝ) / ‖(q : ℂ) - 1 + z‖
          = ((q : ℝ) / ((q : ℝ) - 1 + β)) * (((q : ℝ) - 1 + β) / ‖(q : ℂ) - 1 + z‖) := by
            field_simp [hdenR.ne', hden_pos.ne']
        _ ≤ ((q : ℝ) / ((q : ℝ) - 1 + β)) * Real.exp ((2 / β) * ‖z - (β : ℂ)‖) :=
            mul_le_mul_of_nonneg_left hden_rat (by positivity)
        _ ≤ ((q : ℝ) / ((q : ℝ) - 1 + β)) * Real.exp ((3 / β) * ‖z - (β : ℂ)‖) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_right (by
                have : 2 / β ≤ 3 / β := div_le_div_of_nonneg_right (by norm_num) hβ0.le
                exact this) (norm_nonneg _))) (by positivity)
  have hmain := normConfigWeightPairing_le_of_entrywise_ratio hk hg hπ_bd hM_bd σ
  exact hmain.trans_eq (by congr 2; ring)

/-- **Uniform coloring-endpoint weight perturbation bound (`t = 0`, Potts `q ≥ 3`)**:
for any `x ∈ (0, 1/2]` and any complex `z` with `‖z‖ ≤ x`, every full `d`-regular pairing `g` and
coloring `σ` satisfies `‖w_g(σ, z)‖ ≤ w_g(σ, x) * exp(d * x * n)` with explicit `C_0 = d`
independent of `x` and `q`. -/
theorem weight_perturbation_potts_zero {d q : ℕ} (hq : 3 ≤ q) {x : ℝ} (hx0 : 0 < x)
    (hx_half : x ≤ 1 / 2) {z : ℂ} (hz : ‖z‖ ≤ x) {n : ℕ} {g : RegPairing d n}
    (hg : SimpleGraph.IsPairing g) (σ : Fin n → Fin q) :
    ‖normConfigWeightPairing (pottsKernel d q) g z σ‖ ≤
      partialConfigWeight (pottsKernel d q) g x σ * Real.exp ((d : ℝ) * x * (n : ℝ)) := by
  have hk := safeBetheKernel_potts d (q := q) (by omega) hx0 (by linarith)
  have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hden_lo : (q : ℝ) - 1 - x ≤ ‖(q : ℂ) - 1 + z‖ := by
    have htri := norm_sub_norm_le (((q : ℝ) - 1 : ℝ) : ℂ) (-z)
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ (q : ℝ) - 1), norm_neg,
      show (((q : ℝ) - 1 : ℝ) : ℂ) - (-z) = (q : ℂ) - 1 + z by push_cast; ring] at htri
    linarith
  have hden_ge1 : (1 : ℝ) ≤ (q : ℝ) - 1 - x := by linarith
  have hden_pos : 0 < ‖(q : ℂ) - 1 + z‖ := by linarith
  have hden_ne : (q : ℂ) - 1 + z ≠ 0 := norm_pos_iff.mp hden_pos
  have hdenR : (0 : ℝ) < (q : ℝ) - 1 + x := by linarith
  have hdenx_ne : (q : ℂ) - 1 + (x : ℂ) ≠ 0 := by exact_mod_cast hdenR.ne'
  have hrat : ((q : ℝ) - 1 + x) / ‖(q : ℂ) - 1 + z‖ ≤ Real.exp (2 * x) := by
    calc ((q : ℝ) - 1 + x) / ‖(q : ℂ) - 1 + z‖
        ≤ ((q : ℝ) - 1 + x) / ((q : ℝ) - 1 - x) :=
          div_le_div_of_nonneg_left hdenR.le (by linarith) hden_lo
      _ = 1 + 2 * x / ((q : ℝ) - 1 - x) := by field_simp [(by linarith : (q : ℝ) - 1 - x ≠ 0)]; ring
      _ ≤ 1 + 2 * x := by
          have : 2 * x / ((q : ℝ) - 1 - x) ≤ 2 * x :=
            div_le_self (by linarith) hden_ge1
          linarith
      _ ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have hπ_re : ∀ a : Fin q, ((pottsKernel d q).π (x : ℂ) a).re = 1 / (q : ℝ) := fun a => by
    rw [pottsKernel_π d (by omega) hdenx_ne a,
      show (1 : ℂ) / (q : ℂ) = ((1 / (q : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  have hM_re : ∀ a b : Fin q, ((pottsKernel d q).M (x : ℂ) a b).re =
      (q : ℝ) * (if a = b then x else 1) / ((q : ℝ) - 1 + x) := fun a b => by
    rw [pottsKernel_M d (by omega) hdenx_ne a b,
      show (q : ℂ) * (if a = b then (x : ℂ) else 1) / ((q : ℂ) - 1 + (x : ℂ)) =
        (((q : ℝ) * (if a = b then x else 1) / ((q : ℝ) - 1 + x) : ℝ) : ℂ) by
        split_ifs <;> push_cast <;> rfl, Complex.ofReal_re]
  have hπ_bd : ∀ a : Fin q, ‖(pottsKernel d q).π z a‖ ≤
      ((pottsKernel d q).π (x : ℂ) a).re * Real.exp 0 := fun a => by
    rw [pottsKernel_π d (by omega) hden_ne a, hπ_re a, Real.exp_zero,
      mul_one, norm_div, norm_one, Complex.norm_natCast]
  have hM_bd : ∀ a b : Fin q, ‖(pottsKernel d q).M z a b‖ ≤
      ((pottsKernel d q).M (x : ℂ) a b).re * Real.exp (2 * x) := fun a b => by
    rw [pottsKernel_M d (by omega) hden_ne a b, hM_re a b]
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte, norm_div, norm_mul, Complex.norm_natCast]
      calc (q : ℝ) * ‖z‖ / ‖(q : ℂ) - 1 + z‖
          ≤ (q : ℝ) * x / ‖(q : ℂ) - 1 + z‖ :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz (by linarith)) hden_pos.le
        _ = ((q : ℝ) * x / ((q : ℝ) - 1 + x)) * (((q : ℝ) - 1 + x) / ‖(q : ℂ) - 1 + z‖) := by
            field_simp [hdenR.ne', hden_pos.ne']
        _ ≤ ((q : ℝ) * x / ((q : ℝ) - 1 + x)) * Real.exp (2 * x) :=
            mul_le_mul_of_nonneg_left hrat (by positivity)
    · simp only [hab, ↓reduceIte, mul_one, norm_div, Complex.norm_natCast]
      calc (q : ℝ) / ‖(q : ℂ) - 1 + z‖
          = ((q : ℝ) / ((q : ℝ) - 1 + x)) * (((q : ℝ) - 1 + x) / ‖(q : ℂ) - 1 + z‖) := by
            field_simp [hdenR.ne', hden_pos.ne']
        _ ≤ ((q : ℝ) / ((q : ℝ) - 1 + x)) * Real.exp (2 * x) :=
            mul_le_mul_of_nonneg_left hrat (by positivity)
  have hmain := normConfigWeightPairing_le_of_entrywise_ratio hk hg hπ_bd hM_bd σ
  exact hmain.trans_eq (by congr 2; ring)

/-- Elementary threshold lemma for Step 3–4 of Appendix E.4:
for any `c₂, C₀, x_star > 0`, there exists `x ∈ (0, min x_star (1 / 2)]` such that
`4 * C₀ * x < c₂ * (1 + Real.log (1 / x)) ^ (-6 : ℤ)`. -/
theorem exists_small_x_log_poly_gt_linear {c₂ C₀ x_star : ℝ}
    (hc₂ : 0 < c₂) (hC₀ : 0 < C₀) (hx_star : 0 < x_star) :
    ∃ x : ℝ, 0 < x ∧ x ≤ x_star ∧ x ≤ 1 / 2 ∧
      4 * C₀ * x < c₂ * (1 + Real.log (1 / x)) ^ (-6 : ℤ) := by
  let A : ℝ := (13 : ℝ) ^ 6 * (4 * C₀ / c₂) + 1
  have hA_gt : (13 : ℝ) ^ 6 * (4 * C₀ / c₂) < A := by dsimp only [A]; linarith
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  let u : ℝ := max (max (1 / x_star) 2) (A ^ 2)
  have hu_ge_x : 1 / x_star ≤ u := (le_max_left _ _).trans (le_max_left _ _)
  have hu_ge_2 : (2 : ℝ) ≤ u := (le_max_right _ _).trans (le_max_left _ _)
  have hu_ge_A2 : A ^ 2 ≤ u := le_max_right _ _
  have hu1 : (1 : ℝ) ≤ u := by linarith
  have hu_pos : 0 < u := by linarith
  let x : ℝ := 1 / u
  have hx0 : 0 < x := by positivity
  have hx_le : x ≤ x_star := by
    dsimp only [x]
    rw [one_div, inv_le_comm₀ hu_pos hx_star]
    simpa [one_div] using hu_ge_x
  have hx_half : x ≤ 1 / 2 := by
    dsimp only [x]
    exact one_div_le_one_div_of_le (by norm_num) hu_ge_2
  refine ⟨x, hx0, hx_le, hx_half, ?_⟩
  have h1x : 1 / x = u := one_div_one_div u
  rw [h1x]
  let v : ℝ := u ^ ((1 : ℝ) / 12)
  have hv_ge1 : (1 : ℝ) ≤ v := Real.one_le_rpow hu1 (by norm_num)
  have hv_pos : 0 < v := by linarith
  have hv12 : v ^ 12 = u := by
    dsimp only [v]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]
    norm_num
  have hlog_u : Real.log u ≤ 12 * v := by
    rw [← hv12, Real.log_pow]
    have := Real.log_le_sub_one_of_pos hv_pos
    push_cast; linarith
  have h1log : 1 + Real.log u ≤ 13 * v := by linarith
  have h1log_pos : 0 < 1 + Real.log u := by linarith [Real.log_nonneg hu1]
  have hpow6 : (1 + Real.log u) ^ 6 ≤ (13 : ℝ) ^ 6 * v ^ 6 := by
    calc (1 + Real.log u) ^ 6 ≤ (13 * v) ^ 6 := pow_le_pow_left₀ h1log_pos.le h1log 6
      _ = (13 : ℝ) ^ 6 * v ^ 6 := by rw [mul_pow]
  have hv6_ge : A ≤ v ^ 6 := by
    have hsq : A ^ 2 ≤ (v ^ 6) ^ 2 := by
      have : (v ^ 6) ^ 2 = v ^ 12 := by ring
      rw [this, hv12]; exact hu_ge_A2
    nlinarith [pow_pos hv_pos 6]
  have hmul_lt : 4 * C₀ * x * (1 + Real.log u) ^ 6 < c₂ := by
    have hv6_pos : 0 < v ^ 6 := pow_pos hv_pos 6
    calc 4 * C₀ * x * (1 + Real.log u) ^ 6
        ≤ 4 * C₀ * (1 / u) * ((13 : ℝ) ^ 6 * v ^ 6) :=
          mul_le_mul_of_nonneg_left hpow6 (by positivity)
      _ = (4 * C₀ * (13 : ℝ) ^ 6) / v ^ 6 := by
          rw [← hv12]; field_simp [hv_pos.ne']
      _ < (4 * C₀ * (13 : ℝ) ^ 6) / ((13 : ℝ) ^ 6 * (4 * C₀ / c₂)) :=
          div_lt_div_of_pos_left (by positivity) (by positivity) (hA_gt.trans_le hv6_ge)
      _ = c₂ := by field_simp [hc₂.ne', hC₀.ne']
  rw [_root_.zpow_neg, show (6 : ℤ) = (6 : ℕ) from rfl, zpow_natCast, ← div_eq_mul_inv,
    lt_div_iff₀ (pow_pos h1log_pos 6)]
  exact hmul_lt

/-- **Complete coloring-endpoint analytic continuation (Lemma 4.21 at `t = 0`, Steps 3–4)**:
combining `quantitative_potts_truncation_exponent`, `exists_small_x_log_poly_gt_linear`,
`weight_perturbation_potts_zero`, and `holomorphic_truncation_of_real_errors`, produces an explicit
open disk `Metric.ball (0 : ℂ) r` around `t = 0`, an exponential rate `γ > 0`, and graph truncation
events `E n` satisfying all three bounds of Lemma 4.21 uniformly on `Metric.ball (0 : ℂ) r`. -/
theorem holomorphic_truncation_at_zero_of_uniform_family {d q : ℕ} (hd : 3 ≤ d) (hq : 3 ≤ q)
    {x_star c_star C_star γ_B c_γ M_a : ℝ} (hx_star0 : 0 < x_star) (hx_star1 : x_star ≤ 1)
    (hc_star : 0 < c_star) (hC_star : 0 < C_star) (hγ_B : 0 < γ_B) (hc_γ : 0 < c_γ)
    (hM_a : 0 < M_a) (B : Set (Fin q → Fin q → ℝ))
    (hgap : ∀ x ∈ Set.Ioc (0 : ℝ) x_star,
      ∀ (ρ : Fin q × Fin q → ℝ) (Q : (Fin q × Fin q) → (Fin q × Fin q) → ℝ),
        IsEdgeMarginal ρ Q →
        (fun a b => ρ (a, b)) ∈ B →
        (∀ p q', ((pottsKernel d q).P (x : ℂ) p.1 q'.1).re *
            ((pottsKernel d q).P (x : ℂ) p.2 q'.2).re = 0 → Q p q' = 0) →
        profileBetheRate d
          (fun p => ((pottsKernel d q).π (x : ℂ) p.1).re * ((pottsKernel d q).π (x : ℂ) p.2).re)
          (fun p q' => ((pottsKernel d q).P (x : ℂ) p.1 q'.1).re *
            ((pottsKernel d q).P (x : ℂ) p.2 q'.2).re) ρ Q ≤
          -γ_B * ((∑ p : Fin q × Fin q,
              (ρ p - ((pottsKernel d q).π (x : ℂ) p.1).re *
                ((pottsKernel d q).π (x : ℂ) p.2).re) ^ 2) +
            ∑ p : Fin q × Fin q, ∑ q' : Fin q × Fin q,
              (Q p q' - ((pottsKernel d q).P (x : ℂ) p.1 q'.1).re *
                ((pottsKernel d q).P (x : ℂ) p.2 q'.2).re) ^ 2))
    (hmom_ov : ∀ x ∈ Set.Ioc (0 : ℝ) x_star, ∀ᶠ n : ℕ in admissibleFilter d,
      c_star ≤ partialLocalSecondMomentMean d n (pottsKernel d q) B x ∧
      partialLocalSecondMomentMean d n (pottsKernel d q) B x /
        (partialFirstMoment d n (d * n / 2) (pottsKernel d q) x) ^ 2 ≤ C_star ∧
      (open scoped Classical in
        ∫ y, (∑ τ : Fin n → Fin q,
          if empiricalOverlap y.2 τ ∉ B then partialGibbsProb (pottsKernel d q) y.1 x τ else 0)
          ∂plantedMeasure d n (pottsKernel d q) x) ≤
        Real.exp (-2 * (c_γ * (1 + Real.log (1 / x)) ^ (-2 : ℤ)) * (n : ℝ)))
    (ha_ratio : ∀ x ∈ Set.Ioc (0 : ℝ) x_star, ∀ᶠ n : ℕ in admissibleFilter d,
      ∀ z ∈ Metric.ball (0 : ℂ) x_star,
        partialFirstMoment d n (d * n / 2) (pottsKernel d q) x ≤
          M_a * ‖cmFirstMoment d n (pottsKernel d q) z‖) :
    ∃ r γ : ℝ, 0 < r ∧ r ≤ x_star ∧ 0 < γ ∧
      ∃ E : ∀ n : ℕ, Set (RegPairing d n),
        ∀ᶠ n : ℕ in admissibleFilter d,
          ∀ z ∈ Metric.ball (0 : ℂ) r, ∀ w ∈ Metric.ball (0 : ℂ) r,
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
                  cmFirstMoment d n (pottsKernel d q) w‖ := by
  obtain ⟨c₂, hc₂, hquant⟩ := quantitative_potts_truncation_exponent hd (by omega)
    hx_star1 hc_star hC_star hγ_B hc_γ B hgap hmom_ov
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨x, hx0, hx_le, hx_half, hthresh⟩ :=
    exists_small_x_log_poly_gt_linear hc₂ hd_pos hx_star0
  have hx_mem : x ∈ Set.Ioc (0 : ℝ) x_star := ⟨hx0, hx_le⟩
  let c_tr : ℝ := c₂ * (1 + Real.log (1 / x)) ^ (-6 : ℤ)
  let δ : ℝ := (d : ℝ) * x
  let γ : ℝ := c_tr - 2 * δ
  have hdx : 0 < (d : ℝ) * x := mul_pos hd_pos hx0
  have hγ : 0 < γ := by dsimp only [γ, c_tr, δ]; linarith
  let ε : ℝ := (c_γ * (1 + Real.log (1 / x)) ^ (-2 : ℤ)) / 2
  let E : ∀ n : ℕ, Set (RegPairing d n) := fun n =>
    {g | partialPartitionFn (pottsKernel d q) g x ≤
      partialFirstMoment d n (d * n / 2) (pottsKernel d q) x * Real.exp (ε * (n : ℝ))}
  refine ⟨x, γ, hx0, hx_le, hγ, E, ?_⟩
  have hadm_ev : ∀ᶠ n : ℕ in admissibleFilter d, AdmissibleN d n :=
    Filter.mem_inf_of_right (Filter.mem_principal_self _)
  have hk := safeBetheKernel_potts d (q := q) (by omega) hx0 (by linarith)
  filter_upwards [hquant x hx_mem, ha_ratio x hx_mem, hadm_ev] with n herr hrat hadm
  refine holomorphic_truncation_of_real_errors hadm.2.2 hk B (E n) (D := Metric.ball (0 : ℂ) x)
    (c_tr := c_tr) (δ := δ) (M_a := M_a) (by positivity) hM_a herr ?_ ?_
  · intro z hz g hg σ
    have hz_le : ‖z‖ ≤ x := by
      have hlt : ‖z‖ < x := by simpa [Metric.mem_ball, Complex.dist_eq] using hz
      exact hlt.le
    exact weight_perturbation_potts_zero hq hx0 hx_half hz_le hg σ
  · intro z hz
    exact hrat z (Metric.ball_subset_ball hx_le hz)

end AnalyticContinuation

end Papers.arxiv_2610_40510
