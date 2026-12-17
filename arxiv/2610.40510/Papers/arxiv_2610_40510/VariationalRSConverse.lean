module

/-
Source paper: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2 (2026), Section 4.3 (Proof of Lemma 4.16).
-/

public import Papers.arxiv_2610_40510.RSMeasureProperties
public import Papers.arxiv_2610_40510.VariationalBridges
public import Papers.arxiv_2610_40510.PlantedPinning
public import Papers.arxiv_2610_40510.RevealedEntropyCore
public import Papers.arxiv_2610_40510.ProfileMoments

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Variational RS Converse (Lemma 4.16)

Formalization of Lemma 4.16 (`lem:variational-rs-converse`, Section 4.3) of Zejia Chen, Chunyang
Wang, and Xinyuan Zhang, *Zero-freeness for Random Regular Graphs up to the Replica Symmetry
Breaking Threshold* (arXiv:2610.40510v2).

## Main declarations

* `planted_logZ_sub_log_firstMoment_eq_kl`, `expected_logZ_le_log_firstMoment`: exact KL identity
  `𝔼_{ℚ_n}[log 𝒵_G] - log a_n = D_KL(ℚ_n^G ‖ CM_{n,d})` and Jensen upper bound
  `𝔼_{CM_{n,d}}[log 𝒵_G] ≤ log a_n`.
* `cm_mean_log_of_sublinear_entropy` gives convergence of the normalized mean from the
  relative entropy and switching bounds. This step is also used in Lemma A.4.
* `variational_rs_converse_of_entropy_and_overlap`: abstract Lemma 4.16, deducing free-energy
  convergence `F_n / n →_p 0`, `IsThermoRS`, exponential CM overlap decay, and
  `IsReplicaSymmetric` from subexponential `a_n`, sublinear KL divergence, Gaussian switching
  concentration, and exponential planted overlap decay.
* `cm_log_partialPartitionFn_concentration_hardcore`,
  `cm_log_partialPartitionFn_concentration_potts`:
  Gaussian switching concentration of `log (partialPartitionFn)` under `cmMeasure d n`.
-/

public section

open Complex Filter Matrix MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Finset

namespace Papers.arxiv_2610_40510

/-! ### 1. Abstract Lemma 4.16 (`lem:variational-rs-converse`) and Concentration Lifts -/

section VariationalRSConverse

private lemma SafeBetheKernel.π_im {Ω : Type*} [Fintype Ω] {bk : BetheKernel Ω} {t : ℝ}
    (hk : SafeBetheKernel bk t) (a : Ω) : (bk.π (t : ℂ) a).im = 0 := by
  simp [BetheKernel.π, hk.P_real]

private lemma SafeBetheKernel.M_im {Ω : Type*} [Fintype Ω] {bk : BetheKernel Ω} {t : ℝ}
    (hk : SafeBetheKernel bk t) (a b : Ω) : (bk.M (t : ℂ) a b).im = 0 := by
  have hR : ∀ z : ℂ, z.im = 0 → z = (z.re : ℂ) := fun z hz => Complex.ext rfl hz
  rw [BetheKernel.M, hR _ (hk.P_real a b), hR _ (hk.π_im a), hR _ (hk.π_im b),
    ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_im]

private lemma SafeBetheKernel.normConfigWeight_re_eq {V Ω : Type*} [Fintype V] [Fintype Ω]
    {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t) (G : SimpleGraph V) (σ : V → Ω) :
    ∃ s : Finset (Sym2 V), (normConfigWeight bk G (t : ℂ) σ).re =
      (∏ v : V, (bk.π (t : ℂ) (σ v)).re) *
        ∏ e ∈ s, Sym2.lift
          ⟨fun u v => (bk.M (t : ℂ) (σ u) (σ v)).re, fun _ _ => hk.M_symm _ _⟩ e := by
  have hR : ∀ z : ℂ, z.im = 0 → z = (z.re : ℂ) := fun z hz => Complex.ext rfl hz
  have hπeq : (∏ v : V, bk.π (t : ℂ) (σ v)) =
      ((∏ v : V, (bk.π (t : ℂ) (σ v)).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun v _ => hR _ (hk.π_im (σ v))
  have hMeq : ∀ s : Finset (Sym2 V),
      (∏ e ∈ s,
        Sym2.lift ⟨fun u v => bk.M (t : ℂ) (σ u) (σ v), fun _ _ => bk.M_symm (t : ℂ) _ _⟩ e) =
      ((∏ e ∈ s,
        Sym2.lift ⟨fun u v => (bk.M (t : ℂ) (σ u) (σ v)).re,
          fun _ _ => hk.M_symm _ _⟩ e : ℝ) : ℂ) := fun s => by
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun e _ => by
      induction e using Sym2.ind with | _ u v => exact hR _ (hk.M_im (σ u) (σ v))
  unfold normConfigWeight
  exact ⟨_, by rw [hπeq, hMeq, ← Complex.ofReal_mul, Complex.ofReal_re]⟩

private lemma SafeBetheKernel.normConfigWeight_re_nonneg {V Ω : Type*} [Fintype V] [Fintype Ω]
    {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t) (G : SimpleGraph V) (σ : V → Ω) :
    0 ≤ (normConfigWeight bk G (t : ℂ) σ).re := by
  obtain ⟨s, hs⟩ := hk.normConfigWeight_re_eq G σ
  rw [hs]
  exact mul_nonneg (Finset.prod_nonneg fun v _ => hk.π_nonneg (σ v))
    (Finset.prod_nonneg fun e _ => by
      induction e using Sym2.ind with | _ u v => exact hk.M_nonneg (σ u) (σ v))

/-- Under `SafeBetheKernel bk t`, `Re 𝒵_G(t) > 0` on every graph `G`: the constant configuration
at the safe spin `a₀` has positive weight and every other weight is nonnegative. -/
theorem SafeBetheKernel.normPartitionFn_re_pos {V Ω : Type*} [Fintype V] [DecidableEq V]
    [Fintype Ω] {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t) (G : SimpleGraph V) :
    0 < (normPartitionFn bk G (t : ℂ)).re := by
  obtain ⟨a₀, ha₀⟩ := hk.exists_safe_spin
  obtain ⟨s, hs⟩ := hk.normConfigWeight_re_eq G (fun _ => a₀)
  have hw : 0 < (normConfigWeight bk G (t : ℂ) (fun _ => a₀)).re := by
    rw [hs]
    exact mul_pos (Finset.prod_pos fun _ _ => hk.π_pos a₀)
      (Finset.prod_pos fun e _ => by induction e using Sym2.ind with | _ _ _ => exact ha₀ a₀)
  rw [normPartitionFn, Complex.re_sum]
  exact hw.trans_le (Finset.single_le_sum (fun σ _ => hk.normConfigWeight_re_nonneg G σ)
    (Finset.mem_univ _))

private lemma SafeBetheKernel.partialFirstMoment_pos {d n : ℕ} (heven : Even (d * n))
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
  have hterm : 0 < (cmPartialMeasure d n (d * n / 2)).real {g₀} *
      partialPartitionFn bk g₀ t := mul_pos hg₀ (hk.partialPartitionFn_pos g₀)
  exact hterm.trans_le (Finset.single_le_sum (fun g _ =>
    mul_nonneg measureReal_nonneg (hk.partialPartitionFn_pos g).le) (Finset.mem_univ g₀))

private lemma measureReal_finset_eq_sum_vrs {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (s : Finset α) :
    μ.real (s : Set α) = ∑ x ∈ s, μ.real {x} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.coe_insert, Set.insert_eq, measureReal_union
        (Set.disjoint_singleton_left.mpr (by simpa using ha))
        (Finset.finite_toSet t).measurableSet, Finset.sum_insert ha, ih]

/-- Two-cell log-sum lower bound for KL divergence (arXiv:2610.40510v2, Proof of Lemma 4.16):
for any event `H`, `q(H) * log (1 / p(H)) - log 2 ≤ D_KL(q ‖ p)`. -/
private lemma kl_two_cell_lower_bound {ι : Type*} [Fintype ι]
    {p q : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) (hsupp : ∀ i, p i = 0 → q i = 0)
    (H : Finset ι) (hpH_pos : 0 < ∑ i ∈ H, p i) :
    (∑ i ∈ H, q i) * Real.log (1 / ∑ i ∈ H, p i) - Real.log 2 ≤ finKLDivergence q p := by
  classical
  let qH : ℝ := ∑ i ∈ H, q i
  let pH : ℝ := ∑ i ∈ H, p i
  let qHc : ℝ := ∑ i ∈ Hᶜ, q i
  let pHc : ℝ := ∑ i ∈ Hᶜ, p i
  have hqH_nn : 0 ≤ qH := Finset.sum_nonneg fun i _ => hq0 i
  have hqHc_nn : 0 ≤ qHc := Finset.sum_nonneg fun i _ => hq0 i
  have hpHc_nn : 0 ≤ pHc := Finset.sum_nonneg fun i _ => hp0 i
  have hq_add : qH + qHc = 1 := by
    dsimp only [qH, qHc]; rw [Finset.sum_add_sum_compl, hq1]
  have hp_add : pH + pHc = 1 := by
    dsimp only [pH, pHc]; rw [Finset.sum_add_sum_compl, hp1]
  have hcell : ∀ (S : Finset ι), (0 < ∑ i ∈ S, p i) →
      (∑ i ∈ S, q i) * Real.log ((∑ i ∈ S, q i) / (∑ i ∈ S, p i)) ≤
        ∑ i ∈ S, q i * Real.log (q i / p i) := fun S hpS_pos => by
    let qS := ∑ i ∈ S, q i
    let pS := ∑ i ∈ S, p i
    by_cases hqS0 : qS = 0
    · have hqi0 : ∀ i ∈ S, q i = 0 := fun i hi =>
        le_antisymm (hqS0 ▸ Finset.single_le_sum (fun j _ => hq0 j) hi) (hq0 i)
      rw [show ∑ i ∈ S, q i = 0 from hqS0, zero_mul]
      exact le_of_eq (Finset.sum_eq_zero fun i hi => by simp [hqi0 i hi]).symm
    · have hqS_pos : 0 < qS := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hq0 i) (Ne.symm hqS0)
      have hpt : ∀ i ∈ S, q i * Real.log (qS / pS) + (q i - p i * (qS / pS)) ≤
          q i * Real.log (q i / p i) := fun i _ => by
        by_cases hqi : q i = 0
        · rw [hqi, zero_mul, zero_sub, zero_mul, zero_add]
          exact neg_nonpos.mpr (mul_nonneg (hp0 i) (div_nonneg hqS_pos.le hpS_pos.le))
        · have hqi_pos : 0 < q i := lt_of_le_of_ne (hq0 i) (Ne.symm hqi)
          have hpi_pos : 0 < p i :=
            lt_of_le_of_ne (hp0 i) (Ne.symm fun h => hqi (hsupp i h))
          have hr_pos : 0 < (p i * qS) / (q i * pS) := by positivity
          have hlog := Real.log_le_sub_one_of_pos hr_pos
          have hmul := mul_le_mul_of_nonneg_left hlog hqi_pos.le
          have hlog_eq : Real.log ((p i * qS) / (q i * pS)) =
              Real.log (qS / pS) - Real.log (q i / p i) := by
            rw [Real.log_div (mul_pos hpi_pos hqS_pos).ne' (mul_pos hqi_pos hpS_pos).ne',
              Real.log_mul hpi_pos.ne' hqS_pos.ne', Real.log_mul hqi_pos.ne' hpS_pos.ne',
              Real.log_div hqS_pos.ne' hpS_pos.ne', Real.log_div hqi_pos.ne' hpi_pos.ne']
            ring
          have halg : q i * ((p i * qS) / (q i * pS) - 1) = p i * (qS / pS) - q i := by
            field_simp [hqi_pos.ne', hpS_pos.ne']
          rw [hlog_eq, halg, mul_sub] at hmul
          linarith
      have hsum := Finset.sum_le_sum hpt
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
        ← Finset.sum_mul] at hsum
      have hcancel : qS - pS * (qS / pS) = 0 := by rw [mul_div_cancel₀ _ hpS_pos.ne', sub_self]
      have hcancel' : (∑ i ∈ S, q i) - (∑ i ∈ S, p i) * (qS / pS) = 0 := hcancel
      linarith
  have h1 : qH * Real.log (qH / pH) ≤ ∑ i ∈ H, q i * Real.log (q i / p i) := hcell H hpH_pos
  have h2 : qHc * Real.log qHc ≤ ∑ i ∈ Hᶜ, q i * Real.log (q i / p i) := by
    by_cases hpHc0 : pHc = 0
    · have hpi0 : ∀ i ∈ Hᶜ, p i = 0 := fun i hi =>
        le_antisymm (hpHc0 ▸ Finset.single_le_sum (fun j _ => hp0 j) hi) (hp0 i)
      have hqi0 : ∀ i ∈ Hᶜ, q i = 0 := fun i hi => hsupp i (hpi0 i hi)
      have hqHc0 : qHc = 0 := Finset.sum_eq_zero hqi0
      rw [hqHc0, zero_mul]
      exact le_of_eq (Finset.sum_eq_zero fun i hi => by simp [hqi0 i hi]).symm
    · have hpHc_pos : 0 < pHc := lt_of_le_of_ne hpHc_nn (Ne.symm hpHc0)
      have hcell_c := hcell Hᶜ hpHc_pos
      have hpHc_le1 : pHc ≤ 1 := by linarith
      have hlog_le : qHc * Real.log qHc ≤ qHc * Real.log (qHc / pHc) := by
        by_cases hqHc0 : qHc = 0
        · simp [hqHc0]
        · have hqHc_pos : 0 < qHc := lt_of_le_of_ne hqHc_nn (Ne.symm hqHc0)
          rw [Real.log_div hqHc_pos.ne' hpHc_pos.ne', mul_sub]
          have hlogp : Real.log pHc ≤ 0 := Real.log_nonpos hpHc_nn hpHc_le1
          nlinarith
      exact hlog_le.trans hcell_c
  have hent : -Real.log 2 ≤ qH * Real.log qH + qHc * Real.log qHc := by
    let v : Fin 2 → ℝ := fun i => if i = 0 then qH else qHc
    let u : Fin 2 → ℝ := fun _ => 1 / 2
    have hkl2 := finKLDivergence_nonneg (p := v) (q := u)
      (fun i => by fin_cases i <;> simp [v, hqH_nn, hqHc_nn])
      (by simp [Fin.sum_univ_two, v, hq_add])
      (fun _ => by norm_num [u])
      (by simp [u])
      (fun i h => by simp [u] at h)
    simp only [finKLDivergence, Fin.sum_univ_two, v, u, Fin.isValue, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide] at hkl2
    have hdiv2 : ∀ x : ℝ, x / (1 / 2) = x * 2 := fun x => by ring
    simp_rw [hdiv2] at hkl2
    have hterm1 : qH * Real.log (qH * 2) = qH * Real.log qH + qH * Real.log 2 := by
      by_cases h0 : qH = 0
      · simp [h0]
      · rw [Real.log_mul h0 (by norm_num), mul_add]
    have hterm2 : qHc * Real.log (qHc * 2) = qHc * Real.log qHc + qHc * Real.log 2 := by
      by_cases h0 : qHc = 0
      · simp [h0]
      · rw [Real.log_mul h0 (by norm_num), mul_add]
    rw [hterm1, hterm2] at hkl2
    have hsum_log2 : qH * Real.log 2 + qHc * Real.log 2 = Real.log 2 := by
      rw [← add_mul, hq_add, one_mul]
    linarith
  have hqH_split : qH * Real.log (qH / pH) = qH * Real.log qH + qH * Real.log (1 / pH) := by
    by_cases h0 : qH = 0
    · simp [h0]
    · rw [Real.log_div h0 hpH_pos.ne', one_div, Real.log_inv]; ring
  have hkl_split : finKLDivergence q p =
      (∑ i ∈ H, q i * Real.log (q i / p i)) + ∑ i ∈ Hᶜ, q i * Real.log (q i / p i) := by
    unfold finKLDivergence
    exact (Finset.sum_add_sum_compl H _).symm
  linarith

/-- Exact KL-divergence identity `𝔼_{ℚ_n}[log 𝒵_G] - log a_n = D_KL(ℚ_n^G ‖ CM_{n,d})`. -/
theorem planted_logZ_sub_log_firstMoment_eq_kl {d n : ℕ} (heven : Even (d * n))
    {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t) :
    let a := partialFirstMoment d n (d * n / 2) bk t
    let w : RegPairing d n → ℝ := fun g => (cmMeasure d n).real {g}
    let q : RegPairing d n → ℝ := fun g => w g * partialPartitionFn bk g t / a
    (∫ y, Real.log (partialPartitionFn bk y.1 t) ∂plantedMeasure d n bk t) - Real.log a =
      finKLDivergence q w := by
  intro a w q
  have hj : 2 * (d * n / 2) ≤ d * n := by rcases heven with ⟨k, hk'⟩; omega
  have ha : 0 < a := hk.partialFirstMoment_pos heven
  have hcm_eq : cmPartialMeasure d n (d * n / 2) = cmMeasure d n :=
    cmPartialMeasure_max_eq_cmMeasure heven
  have hprob_cm : IsProbabilityMeasure (cmMeasure d n) := by
    rw [← hcm_eq]; exact isProbabilityMeasure_cmPartialMeasure hj
  have hprob_q : IsProbabilityMeasure (plantedMeasure d n bk t) :=
    isProbabilityMeasure_plantedPartialMeasure hk.π_nonneg hk.M_nonneg ha
  have hint : ∫ y, Real.log (partialPartitionFn bk y.1 t) ∂plantedMeasure d n bk t =
      ∑ g : RegPairing d n, q g * Real.log (partialPartitionFn bk g t) := by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp_rw [smul_eq_mul, plantedMeasure,
      plantedPartialMeasure_real_singleton hk.π_nonneg hk.M_nonneg ha, hcm_eq,
      ← Finset.sum_mul, ← Finset.sum_div, ← Finset.mul_sum]
    rfl
  have hq_sum : ∑ g : RegPairing d n, q g = 1 := by
    have ha_sum : ∑ g : RegPairing d n, w g * partialPartitionFn bk g t = a := by
      dsimp only [a, partialFirstMoment]
      rw [hcm_eq, integral_fintype Integrable.of_finite]
      rfl
    simp only [q, ← Finset.sum_div, ha_sum, div_self ha.ne']
  rw [hint, finKLDivergence]
  have hsub : ∑ g : RegPairing d n, q g * Real.log (partialPartitionFn bk g t) - Real.log a =
      ∑ g : RegPairing d n, q g * (Real.log (partialPartitionFn bk g t) - Real.log a) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq_sum, one_mul]
  rw [hsub]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hw : w g = 0
  · simp [q, hw]
  · have hw_pos : 0 < w g := lt_of_le_of_ne measureReal_nonneg (Ne.symm hw)
    have hZ_pos : 0 < partialPartitionFn bk g t := hk.partialPartitionFn_pos g
    have hrat : q g / w g = partialPartitionFn bk g t / a := by
      dsimp only [q]; field_simp [hw_pos.ne', ha.ne']
    rw [hrat, Real.log_div hZ_pos.ne' ha.ne']

/-- Jensen's inequality `𝔼_{CM_{n,d}}[log 𝒵_G(t)] ≤ log a_n(t)`. -/
theorem expected_logZ_le_log_firstMoment {d n : ℕ} (heven : Even (d * n))
    {Ω : Type*} [Fintype Ω] {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t) :
    ∫ g, Real.log (partialPartitionFn bk g t) ∂cmMeasure d n ≤
      Real.log (partialFirstMoment d n (d * n / 2) bk t) := by
  have hj : 2 * (d * n / 2) ≤ d * n := by rcases heven with ⟨k, hk'⟩; omega
  have ha : 0 < partialFirstMoment d n (d * n / 2) bk t := hk.partialFirstMoment_pos heven
  have hcm_eq : cmPartialMeasure d n (d * n / 2) = cmMeasure d n :=
    cmPartialMeasure_max_eq_cmMeasure heven
  have hprob_cm : IsProbabilityMeasure (cmMeasure d n) := by
    rw [← hcm_eq]; exact isProbabilityMeasure_cmPartialMeasure hj
  have ha_eq : ∫ g, partialPartitionFn bk g t ∂cmMeasure d n =
      partialFirstMoment d n (d * n / 2) bk t := by
    rw [partialFirstMoment, hcm_eq]
  have hpt : ∀ g : RegPairing d n,
      Real.log (partialPartitionFn bk g t) - Real.log (partialFirstMoment d n (d * n / 2) bk t) ≤
        partialPartitionFn bk g t / partialFirstMoment d n (d * n / 2) bk t - 1 := fun g => by
    rw [← Real.log_div (hk.partialPartitionFn_pos g).ne' ha.ne']
    exact Real.log_le_sub_one_of_pos (div_pos (hk.partialPartitionFn_pos g) ha)
  have hint := integral_mono (Integrable.of_finite (μ := cmMeasure d n))
    (Integrable.of_finite (μ := cmMeasure d n)) hpt
  rw [integral_sub Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite, integral_const, integral_const,
    probReal_univ, one_smul, one_smul, integral_div, ha_eq, div_self ha.ne', sub_self] at hint
  linarith

/-- The mean log normalized partition function is sublinear as soon as the planted
relative entropy is sublinear, the first moment is subexponential, and the switching
tail is Gaussian. No overlap or uniqueness estimate is needed for this step. -/
theorem cm_mean_log_of_sublinear_entropy {d : ℕ}
    {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t)
    (ha_subexp : Tendsto (fun n : ℕ =>
        Real.log (partialFirstMoment d n (d * n / 2) bk t) / (n : ℝ))
      (admissibleFilter d) (𝓝 0))
    (hkl_sublin : Tendsto (fun n : ℕ =>
        ((∫ y, Real.log (partialPartitionFn bk y.1 t) ∂plantedMeasure d n bk t) -
          Real.log (partialFirstMoment d n (d * n / 2) bk t)) / (n : ℝ))
      (admissibleFilter d) (𝓝 0))
    (hconc : ∃ c > 0, ∀ n ≥ 1, Even (d * n) → ∀ u ≥ 0,
      (cmMeasure d n).real {g | u ≤ |Real.log (partialPartitionFn bk g t) -
          ∫ τ, Real.log (partialPartitionFn bk τ t) ∂cmMeasure d n|} ≤
        2 * Real.exp (-c * u ^ 2 / (n : ℝ))) :
    Tendsto (fun n : ℕ =>
      (∫ g, Real.log (partialPartitionFn bk g t) ∂cmMeasure d n) / (n : ℝ))
      (admissibleFilter d) (𝓝 0) := by
  classical
  rcases hconc with ⟨c_sw, hc_sw, htail_sw⟩
  have hadm_ev : ∀ᶠ n in admissibleFilter d, AdmissibleN d n :=
    Filter.mem_inf_of_right (Filter.mem_principal_self _)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hupper_ev : ∀ᶠ n in admissibleFilter d,
      (∫ g, Real.log (partialPartitionFn bk g t) ∂cmMeasure d n) / (n : ℝ) < ε := by
    have ha_lt := (Metric.tendsto_nhds.mp ha_subexp) ε hε
    filter_upwards [ha_lt, hadm_ev] with n hn hadm
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := hadm.2.1; omega)
    have hjens := expected_logZ_le_log_firstMoment hadm.2.2 hk
    have h1 : (∫ g, Real.log (partialPartitionFn bk g t) ∂cmMeasure d n) / (n : ℝ) ≤
        Real.log (partialFirstMoment d n (d * n / 2) bk t) / (n : ℝ) :=
      div_le_div_of_nonneg_right hjens hn_pos.le
    have h2 : |Real.log (partialFirstMoment d n (d * n / 2) bk t) / (n : ℝ)| < ε := by
      rw [Real.dist_eq, sub_zero] at hn; exact hn
    linarith [(abs_lt.mp h2).2]
  have hlower_ev : ∀ᶠ n in admissibleFilter d,
      -ε < (∫ g, Real.log (partialPartitionFn bk g t) ∂cmMeasure d n) / (n : ℝ) := by
    let cε : ℝ := c_sw * (ε / 2) ^ 2 / 2
    have hcε : 0 < cε := by positivity
    have ha_small := (Metric.tendsto_nhds.mp ha_subexp) (ε / 4) (by linarith)
    have hkl_small := (Metric.tendsto_nhds.mp hkl_sublin) (cε / 4) (by linarith)
    have hbig : ∀ᶠ n : ℕ in Filter.atTop,
        Real.log 2 ≤ (cε / 4) * (n : ℝ) ∧
        Real.log 2 ≤ (c_sw * (ε / 2) ^ 2 / 2) * (n : ℝ) ∧
        Real.exp (-(ε / 4) * (n : ℝ)) ≤ 1 / 2 := by
      have h1 : ∀ᶠ n : ℕ in Filter.atTop, Real.log 2 / (cε / 4) ≤ (n : ℝ) :=
        tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop _)
      have h2 : ∀ᶠ n : ℕ in Filter.atTop,
          Real.log 2 / (c_sw * (ε / 2) ^ 2 / 2) ≤ (n : ℝ) :=
        tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop _)
      have h3 : ∀ᶠ n : ℕ in Filter.atTop,
          Real.log 2 / (ε / 4) ≤ (n : ℝ) :=
        tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop _)
      filter_upwards [h1, h2, h3] with n hn1 hn2 hn3
      refine ⟨?_, ?_, ?_⟩
      · have := mul_le_mul_of_nonneg_left hn1 (by positivity : (0 : ℝ) ≤ cε / 4)
        rwa [mul_div_cancel₀ _ (by positivity)] at this
      · have := mul_le_mul_of_nonneg_left hn2
          (by positivity : (0 : ℝ) ≤ c_sw * (ε / 2) ^ 2 / 2)
        rwa [mul_div_cancel₀ _ (by positivity)] at this
      · have hle : Real.log 2 ≤ (ε / 4) * (n : ℝ) := by
          have := mul_le_mul_of_nonneg_left hn3 (by positivity : (0 : ℝ) ≤ ε / 4)
          rwa [mul_div_cancel₀ _ (by positivity)] at this
        calc Real.exp (-(ε / 4) * (n : ℝ))
            ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
          _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
    filter_upwards [ha_small, hkl_small, Filter.mem_inf_of_left hbig, hadm_ev] with
        n hna hnkl ⟨hlog2_1, hlog2_2, hexp_half⟩ hadm
    by_contra hle_neg; push Not at hle_neg
    have hn1 : 1 ≤ n := by have := hadm.2.1; omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hprob_cm : IsProbabilityMeasure (cmMeasure d n) := isProbabilityMeasure_cmMeasure hadm
    have ha_pos : 0 < partialFirstMoment d n (d * n / 2) bk t :=
      hk.partialFirstMoment_pos hadm.2.2
    let a := partialFirstMoment d n (d * n / 2) bk t
    let F : RegPairing d n → ℝ := fun g => Real.log (partialPartitionFn bk g t)
    let μF : ℝ := ∫ τ, F τ ∂cmMeasure d n
    have hμF_le : μF ≤ -ε * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_right hle_neg hn_pos.le
      rwa [div_mul_cancel₀ _ hn_pos.ne'] at this
    let H : Finset (RegPairing d n) := Finset.univ.filter fun g => -(ε / 2) * (n : ℝ) < F g
    let w : RegPairing d n → ℝ := fun g => (cmMeasure d n).real {g}
    let q : RegPairing d n → ℝ := fun g => w g * partialPartitionFn bk g t / a
    have hw_sum : ∑ g, w g = 1 := by simp [w]
    have hq_nn : ∀ g, 0 ≤ q g := fun g =>
      div_nonneg (mul_nonneg measureReal_nonneg (hk.partialPartitionFn_pos g).le) ha_pos.le
    have hq_sum : ∑ g, q g = 1 := by
      have ha_sum : ∑ g, w g * partialPartitionFn bk g t = a := by
        dsimp only [a]; rw [partialFirstMoment, cmPartialMeasure_max_eq_cmMeasure hadm.2.2,
          integral_fintype Integrable.of_finite]
        rfl
      simp only [q, ← Finset.sum_div, ha_sum]
      exact div_self ha_pos.ne'
    have hqHc : ∑ g ∈ Hᶜ, q g ≤ 1 / 2 := by
      have hle_a : Real.exp (-(ε / 4) * (n : ℝ)) ≤ a := by
        have habs : |Real.log a / (n : ℝ)| < ε / 4 := by
          rw [Real.dist_eq, sub_zero] at hna; exact hna
        have hlo : -(ε / 4) * (n : ℝ) ≤ Real.log a := by
          have := mul_le_mul_of_nonneg_right (abs_lt.mp habs).1.le hn_pos.le
          rwa [div_mul_cancel₀ _ hn_pos.ne'] at this
        exact (Real.exp_le_exp.mpr hlo).trans_eq (Real.exp_log ha_pos)
      calc ∑ g ∈ Hᶜ, q g
          = (∑ g ∈ Hᶜ, w g * partialPartitionFn bk g t) / a := by
              simp only [q, ← Finset.sum_div]
        _ ≤ (∑ g ∈ Hᶜ, w g * Real.exp (-(ε / 2) * (n : ℝ))) / a := by
              refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun g hg => ?_) ha_pos.le
              have hnotH : F g ≤ -(ε / 2) * (n : ℝ) := by
                have := Finset.mem_compl.mp hg
                simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this
                exact this
              exact mul_le_mul_of_nonneg_left
                ((Real.exp_log (hk.partialPartitionFn_pos g)).symm.trans_le
                  (Real.exp_le_exp.mpr hnotH)) measureReal_nonneg
        _ ≤ (1 * Real.exp (-(ε / 2) * (n : ℝ))) / a := by
              rw [← Finset.sum_mul]
              refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
                (Real.exp_pos _).le) ha_pos.le
              exact (Finset.sum_le_univ_sum_of_nonneg fun _ => measureReal_nonneg).trans_eq hw_sum
        _ ≤ Real.exp (-(ε / 2) * (n : ℝ)) / Real.exp (-(ε / 4) * (n : ℝ)) := by
              rw [one_mul]; exact div_le_div_of_nonneg_left (Real.exp_pos _).le
                (Real.exp_pos _) hle_a
        _ = Real.exp (-(ε / 4) * (n : ℝ)) := by rw [← Real.exp_sub]; congr 1; ring
        _ ≤ 1 / 2 := hexp_half
    have hqH_ge : 1 / 2 ≤ ∑ g ∈ H, q g := by
      have hadd := Finset.sum_add_sum_compl H q; linarith
    have hpH_le : ∑ g ∈ H, w g ≤ Real.exp (-cε * (n : ℝ)) := by
      have hsub : (H : Set (RegPairing d n)) ⊆
          {g | (ε / 2) * (n : ℝ) ≤ |F g - μF|} := fun g hg => by
        have hgF : -(ε / 2) * (n : ℝ) < F g := (Finset.mem_filter.mp (Finset.mem_coe.mp hg)).2
        exact (by linarith : (ε / 2) * (n : ℝ) ≤ F g - μF).trans (le_abs_self _)
      have hmeas_eq : ∑ g ∈ H, w g = (cmMeasure d n).real (H : Set (RegPairing d n)) :=
        (measureReal_finset_eq_sum_vrs (cmMeasure d n) H).symm
      have hconc_bd := htail_sw n hn1 hadm.2.2 ((ε / 2) * (n : ℝ)) (by positivity)
      have hexp_eq : -c_sw * ((ε / 2) * (n : ℝ)) ^ 2 / (n : ℝ) =
          -(c_sw * (ε / 2) ^ 2) * (n : ℝ) := by field_simp [hn_pos.ne']
      rw [hexp_eq] at hconc_bd
      calc ∑ g ∈ H, w g
          ≤ (cmMeasure d n).real {g | (ε / 2) * (n : ℝ) ≤ |F g - μF|} := by
              rw [hmeas_eq]; exact measureReal_mono hsub
        _ ≤ 2 * Real.exp (-(c_sw * (ε / 2) ^ 2) * (n : ℝ)) := hconc_bd
        _ = Real.exp (Real.log 2) * Real.exp (-(c_sw * (ε / 2) ^ 2) * (n : ℝ)) := by
              rw [Real.exp_log (by norm_num)]
        _ = Real.exp (Real.log 2 + -(c_sw * (ε / 2) ^ 2) * (n : ℝ)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (-cε * (n : ℝ)) := Real.exp_le_exp.mpr (by dsimp only [cε]; linarith)
    have hpH_pos : 0 < ∑ g ∈ H, w g := by
      by_contra hle0; push Not at hle0
      have hwH0 : ∀ g ∈ H, w g = 0 := fun g hg =>
        le_antisymm (hle0.trans' (Finset.single_le_sum (fun _ _ => measureReal_nonneg) hg))
          measureReal_nonneg
      have hqH0 : ∑ g ∈ H, q g = 0 := Finset.sum_eq_zero fun g hg => by simp [q, hwH0 g hg]
      linarith [hqH_ge, hqH0]
    have hkl_ge := kl_two_cell_lower_bound (fun _ => measureReal_nonneg) hw_sum hq_nn hq_sum
      (fun g h => by simp [q, w, h]) H hpH_pos
    have hlog_inv : cε * (n : ℝ) ≤ Real.log (1 / ∑ g ∈ H, w g) := by
      rw [one_div, Real.log_inv]
      have := Real.log_le_log hpH_pos hpH_le
      rw [Real.log_exp] at this; linarith
    have hkl_eq := planted_logZ_sub_log_firstMoment_eq_kl hadm.2.2 hk
    have hkl_lt : finKLDivergence q w < (cε / 4) * (n : ℝ) := by
      have habs : |finKLDivergence q w / (n : ℝ)| < cε / 4 := by
        rw [Real.dist_eq, sub_zero, hkl_eq] at hnkl; exact hnkl
      have := mul_lt_mul_of_pos_right (abs_lt.mp habs).2 hn_pos
      rwa [div_mul_cancel₀ _ hn_pos.ne'] at this
    have hmul_ge : (1 / 2) * (cε * (n : ℝ)) ≤ (∑ g ∈ H, q g) * Real.log (1 / ∑ g ∈ H, w g) :=
      mul_le_mul hqH_ge hlog_inv (by positivity) (by linarith)
    linarith
  filter_upwards [hupper_ev, hlower_ev] with n hu hl
  rw [Real.dist_eq, sub_zero]; exact abs_lt.mpr ⟨hl, hu⟩

/-- **Abstract Lemma 4.16 (`lem:variational-rs-converse`, Section 4.3)**:
for a `SafeBetheKernel bk t` with real `φ(t)`, given subexponential `a_n(t)`, sublinear KL
divergence `D_KL(ℚ_n^G ‖ CM_{n,d}) = o(n)`, Gaussian switching concentration of `log 𝒵_G(t)`
under `CM_{n,d}`, and exponential overlap decay under the planted law `ℚ_n`, both thermodynamic
replica symmetry (`IsThermoRS bk d t`) and geometric replica symmetry (`IsReplicaSymmetric bk d t`)
hold under `𝒢_{n,d}`. -/
theorem variational_rs_converse_of_entropy_and_overlap {d : ℕ} (hd : 3 ≤ d)
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t) (hφ_im : (bk.φ (t : ℂ)).im = 0)
    (ha_subexp : Tendsto (fun n : ℕ =>
        Real.log (partialFirstMoment d n (d * n / 2) bk t) / (n : ℝ))
      (admissibleFilter d) (𝓝 0))
    (hkl_sublin : Tendsto (fun n : ℕ =>
        ((∫ y, Real.log (partialPartitionFn bk y.1 t) ∂plantedMeasure d n bk t) -
          Real.log (partialFirstMoment d n (d * n / 2) bk t)) / (n : ℝ))
      (admissibleFilter d) (𝓝 0))
    (hconc : ∃ c > 0, ∀ n ≥ 1, Even (d * n) → ∀ u ≥ 0,
      (cmMeasure d n).real {g | u ≤ |Real.log (partialPartitionFn bk g t) -
          ∫ τ, Real.log (partialPartitionFn bk τ t) ∂cmMeasure d n|} ≤
        2 * Real.exp (-c * u ^ 2 / (n : ℝ)))
    (hoverlap : ∀ η > 0, ∃ c > 0, ∀ᶠ n in admissibleFilter d,
      (∫ y, (∑ τ : Fin n → Ω,
        if (∃ a b : Ω, η ≤ |empiricalOverlap y.2 τ a b -
            (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) b).re|)
        then partialGibbsProb bk y.1 t τ else 0) ∂plantedMeasure d n bk t) ≤
        Real.exp (-c * (n : ℝ))) :
    Tendsto (fun n : ℕ =>
        (∫ g, Real.log (partialPartitionFn bk g t) ∂cmMeasure d n) / (n : ℝ))
      (admissibleFilter d) (𝓝 0) ∧
    (∀ ε > 0, Tendsto (fun n : ℕ =>
        (cmMeasure d n).real {g | ε ≤ |Real.log (partialPartitionFn bk g t) / (n : ℝ)|})
      (admissibleFilter d) (𝓝 0)) ∧
    IsThermoRS bk d t ∧
    (∀ η > 0, ∃ c > 0, ∀ᶠ n in admissibleFilter d,
      (∫ g, (∑ σ : Fin n → Ω, ∑ τ : Fin n → Ω,
        if (∃ a b : Ω, η ≤ |empiricalOverlap σ τ a b -
            (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) b).re|)
        then partialGibbsProb bk g t σ * partialGibbsProb bk g t τ else 0) ∂cmMeasure d n) ≤
        Real.exp (-c * (n : ℝ))) ∧
    IsReplicaSymmetric bk d t := by
  classical
  have hmean_zero := cm_mean_log_of_sublinear_entropy hk ha_subexp hkl_sublin hconc
  rcases hconc with ⟨c_sw, hc_sw, htail_sw⟩
  obtain ⟨p₀, hp₀, hsimp_ev⟩ := simplicity_prob_lower hd
  have hadm_ev : ∀ᶠ n in admissibleFilter d, AdmissibleN d n :=
    Filter.mem_inf_of_right (Filter.mem_principal_self _)
  -- Step 2: `F_n / n →_p 0` under `CM_{n,d}`.
  have hprob_cm_zero : ∀ ε > 0, Tendsto (fun n : ℕ =>
      (cmMeasure d n).real {g | ε ≤ |Real.log (partialPartitionFn bk g t) / (n : ℝ)|})
      (admissibleFilter d) (𝓝 0) := by
    intro ε hε
    have hmean_ev := (Metric.tendsto_nhds.mp hmean_zero) (ε / 2) (by linarith)
    have hupper : Tendsto (fun n : ℕ => 2 * Real.exp (-(c_sw * (ε / 2) ^ 2) * (n : ℝ)))
        (admissibleFilter d) (𝓝 0) := by
      have ha : 0 < c_sw * (ε / 2) ^ 2 := by positivity
      have hexp0 : Tendsto (fun n : ℕ => Real.exp (-(c_sw * (ε / 2) ^ 2) * (n : ℝ)))
          atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp <| by
          simpa [neg_mul] using Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha)
            tendsto_natCast_atTop_atTop
      rw [admissibleFilter]
      simpa using (hexp0.mono_left inf_le_left).const_mul (2 : ℝ)
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hupper
    filter_upwards [hmean_ev, hadm_ev] with n hmn hadm
    have hn1 : 1 ≤ n := by have := hadm.2.1; omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hprob_cm : IsProbabilityMeasure (cmMeasure d n) := isProbabilityMeasure_cmMeasure hadm
    have hmn_abs : |(∫ τ, Real.log (partialPartitionFn bk τ t) ∂cmMeasure d n) / (n : ℝ)| <
        ε / 2 := by rw [Real.dist_eq, sub_zero] at hmn; exact hmn
    have hsub : {g : RegPairing d n | ε ≤ |Real.log (partialPartitionFn bk g t) / (n : ℝ)|} ⊆
        {g | (ε / 2) * (n : ℝ) ≤ |Real.log (partialPartitionFn bk g t) -
          ∫ τ, Real.log (partialPartitionFn bk τ t) ∂cmMeasure d n|} := fun g hg => by
      have hg' : ε ≤ |Real.log (partialPartitionFn bk g t) / (n : ℝ)| := hg
      have htri : |Real.log (partialPartitionFn bk g t) / (n : ℝ)| ≤
          |(Real.log (partialPartitionFn bk g t) -
            ∫ τ, Real.log (partialPartitionFn bk τ t) ∂cmMeasure d n) / (n : ℝ)| +
          |(∫ τ, Real.log (partialPartitionFn bk τ t) ∂cmMeasure d n) / (n : ℝ)| := by
        simpa [sub_div] using abs_sub_le (Real.log (partialPartitionFn bk g t) / (n : ℝ))
          ((∫ τ, Real.log (partialPartitionFn bk τ t) ∂cmMeasure d n) / (n : ℝ)) 0
      have hdiv_ge : ε / 2 ≤ |(Real.log (partialPartitionFn bk g t) -
          ∫ τ, Real.log (partialPartitionFn bk τ t) ∂cmMeasure d n) / (n : ℝ)| := by linarith
      rw [abs_div, abs_of_pos hn_pos, le_div_iff₀ hn_pos] at hdiv_ge
      exact hdiv_ge
    have hbd := htail_sw n hn1 hadm.2.2 ((ε / 2) * (n : ℝ)) (by positivity)
    rw [show -c_sw * ((ε / 2) * (n : ℝ)) ^ 2 / (n : ℝ) = -(c_sw * (ε / 2) ^ 2) * (n : ℝ) by
      field_simp [hn_pos.ne']] at hbd
    exact (measureReal_mono hsub).trans hbd
  -- Step 3: `IsThermoRS bk d t` by conditioning on `IsSimplePairing`.
  have hthermo : IsThermoRS bk d t := by
    intro ε hε
    have hupper : Tendsto (fun n : ℕ =>
        p₀⁻¹ * (cmMeasure d n).real {g | ε ≤ |Real.log (partialPartitionFn bk g t) / (n : ℝ)|})
        (admissibleFilter d) (𝓝 0) := by
      simpa using (hprob_cm_zero ε hε).const_mul p₀⁻¹
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hupper
    filter_upwards [Filter.mem_inf_of_left hsimp_ev, hadm_ev] with n hsp hadm
    have hprob_cm : IsProbabilityMeasure (cmMeasure d n) := isProbabilityMeasure_cmMeasure hadm
    have hp_ge : p₀ ≤ (cmMeasure d n).real {σ | SimpleGraph.IsSimplePairing σ} := hsp hadm
    have hPA_ne : (cmMeasure d n) {σ | SimpleGraph.IsSimplePairing σ} ≠ 0 := fun h0 =>
      (lt_of_lt_of_le hp₀ hp_ge).ne' (by rw [Measure.real, h0, ENNReal.toReal_zero])
    let S : Set (SimpleGraph (Fin n)) := {G | ¬ (0 < (canonicalPartitionFn bk G (t : ℂ)).re ∧
      |Real.log (canonicalPartitionFn bk G (t : ℂ)).re / (n : ℝ) - (bk.φ (t : ℂ)).re| < ε)}
    have hrrg_eq : (rrgMeasure d n).real S =
        ((cmMeasure d n).real {σ | SimpleGraph.IsSimplePairing σ})⁻¹ *
          (cmMeasure d n).real ({σ | SimpleGraph.IsSimplePairing σ} ∩
            SimpleGraph.pairingToSimpleGraph ⁻¹' S) := by
      rw [← map_cond_isSimplePairing_cmMeasure d n, Measure.real,
        Measure.map_apply (measurable_of_countable _) (Set.toFinite S).measurableSet,
        ProbabilityTheory.cond, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
        ENNReal.toReal_inv, Measure.restrict_apply MeasurableSet.of_discrete, Set.inter_comm]
      rfl
    have hsub : {σ : RegPairing d n | SimpleGraph.IsSimplePairing σ} ∩
          SimpleGraph.pairingToSimpleGraph ⁻¹' S ⊆
        {g | ε ≤ |Real.log (partialPartitionFn bk g t) / (n : ℝ)|} := by
      rintro g ⟨hgS, hgBad⟩
      have hG_re : (canonicalPartitionFn bk (SimpleGraph.pairingToSimpleGraph g) (t : ℂ)).re =
          Real.exp ((n : ℝ) * (bk.φ (t : ℂ)).re) * partialPartitionFn bk g t := by
        have hφ_eq : bk.φ (t : ℂ) = ((bk.φ (t : ℂ)).re : ℂ) := Complex.ext rfl hφ_im
        have hC_pow : bk.C (t : ℂ) ^ n = ((Real.exp ((n : ℝ) * (bk.φ (t : ℂ)).re) : ℝ) : ℂ) := by
          rw [BetheKernel.C, hφ_eq, ← Complex.ofReal_exp, ← Complex.ofReal_pow,
            ← Real.exp_nat_mul, Complex.ofReal_re]
        have hZ_im : (normPartitionFn bk (SimpleGraph.pairingToSimpleGraph g) (t : ℂ)).im = 0 := by
          rw [← normPartitionFnPairing_eq_of_isSimplePairing bk hgS (t : ℂ), normPartitionFnPairing,
            Complex.im_sum]
          refine Finset.sum_eq_zero fun σ _ => ?_
          have hR : ∀ z : ℂ, z.im = 0 → z = (z.re : ℂ) := fun z hz => Complex.ext rfl hz
          have h1 : (∏ v : Fin n, bk.π (t : ℂ) (σ v)) =
              ((∏ v : Fin n, (bk.π (t : ℂ) (σ v)).re : ℝ) : ℂ) := by
            rw [Complex.ofReal_prod]; exact Finset.prod_congr rfl fun v _ => hR _ (hk.π_im (σ v))
          have h2 : (∏ e ∈ pairingEdges g,
                Sym2.lift ⟨fun x y : RegHalfEdge d n => bk.M (t : ℂ) (σ x.1) (σ y.1),
                  fun _ _ => bk.M_symm (t : ℂ) _ _⟩ e) =
              ((partialEdgeWeight bk g t σ : ℝ) : ℂ) := by
            rw [partialEdgeWeight, partialPairingEdges_eq_pairingEdges hgS.isPairing,
              Complex.ofReal_prod]
            exact Finset.prod_congr rfl fun e _ => by
              induction e using Sym2.ind with | _ x y => exact hR _ (hk.M_im (σ x.1) (σ y.1))
          rw [normConfigWeightPairing, h1, h2, ← Complex.ofReal_mul, Complex.ofReal_im]
        have hZ_re : (normPartitionFn bk (SimpleGraph.pairingToSimpleGraph g) (t : ℂ)).re =
            partialPartitionFn bk g t := by
          rw [← normPartitionFnPairing_eq_of_isSimplePairing bk hgS (t : ℂ),
            ← partialPartitionFn_eq_normPartitionFnPairing_re bk hgS.isPairing hk.P_real]
        rw [canonicalPartitionFn, Fintype.card_fin, hC_pow, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, hZ_re]
      have hpos :
          0 < (canonicalPartitionFn bk (SimpleGraph.pairingToSimpleGraph g) (t : ℂ)).re := by
        rw [hG_re]; exact mul_pos (Real.exp_pos _) (hk.partialPartitionFn_pos g)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := hadm.2.1; omega)
      have hlog_eq : Real.log (canonicalPartitionFn bk (SimpleGraph.pairingToSimpleGraph g)
            (t : ℂ)).re / (n : ℝ) - (bk.φ (t : ℂ)).re =
          Real.log (partialPartitionFn bk g t) / (n : ℝ) := by
        rw [hG_re, Real.log_mul (Real.exp_pos _).ne' (hk.partialPartitionFn_pos g).ne',
          Real.log_exp, add_div, mul_div_cancel_left₀ _ hn_pos.ne', add_sub_cancel_left]
      have hge : ε ≤ |Real.log (canonicalPartitionFn bk (SimpleGraph.pairingToSimpleGraph g)
          (t : ℂ)).re / (n : ℝ) - (bk.φ (t : ℂ)).re| := by
        have hnot :
            ¬ (0 < (canonicalPartitionFn bk (SimpleGraph.pairingToSimpleGraph g) (t : ℂ)).re ∧
            |Real.log (canonicalPartitionFn bk (SimpleGraph.pairingToSimpleGraph g) (t : ℂ)).re /
              (n : ℝ) - (bk.φ (t : ℂ)).re| < ε) := hgBad
        push Not at hnot
        exact hnot hpos
      rwa [hlog_eq] at hge
    rw [hrrg_eq]
    exact mul_le_mul (inv_anti₀ hp₀ hp_ge) (measureReal_mono hsub) measureReal_nonneg
      (inv_nonneg.mpr hp₀.le)
  -- Step 4: Exponential CM overlap decay from planted overlap decay.
  have hcm_overlap : ∀ η > 0, ∃ c > 0, ∀ᶠ n in admissibleFilter d,
      (∫ g, (∑ σ : Fin n → Ω, ∑ τ : Fin n → Ω,
        if (∃ a b : Ω, η ≤ |empiricalOverlap σ τ a b -
            (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) b).re|)
        then partialGibbsProb bk g t σ * partialGibbsProb bk g t τ else 0) ∂cmMeasure d n) ≤
        Real.exp (-c * (n : ℝ)) := by
    intro η hη
    obtain ⟨cη, hcη, hq_ev⟩ := hoverlap η hη
    let c' : ℝ := min (c_sw * (cη / 4) ^ 2) (cη / 4)
    have hc' : 0 < c' := lt_min (by positivity) (by positivity)
    refine ⟨c' / 2, by positivity, ?_⟩
    have hmean_ev := (Metric.tendsto_nhds.mp hmean_zero) (cη / 4) (by linarith)
    have ha_ev := (Metric.tendsto_nhds.mp ha_subexp) (cη / 4) (by linarith)
    have hbig : ∀ᶠ n : ℕ in Filter.atTop, Real.log 3 ≤ (c' / 2) * (n : ℝ) := by
      have h1 : ∀ᶠ n : ℕ in Filter.atTop, Real.log 3 / (c' / 2) ≤ (n : ℝ) :=
        tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop _)
      filter_upwards [h1] with n hn
      have := mul_le_mul_of_nonneg_left hn (by positivity : (0 : ℝ) ≤ c' / 2)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    filter_upwards [hq_ev, hmean_ev, ha_ev, Filter.mem_inf_of_left hbig, hadm_ev] with
        n hqn hmn hna hlog3 hadm
    have hn1 : 1 ≤ n := by have := hadm.2.1; omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hprob_cm : IsProbabilityMeasure (cmMeasure d n) := isProbabilityMeasure_cmMeasure hadm
    have ha_pos : 0 < partialFirstMoment d n (d * n / 2) bk t :=
      hk.partialFirstMoment_pos hadm.2.2
    have hprob_q : IsProbabilityMeasure (plantedMeasure d n bk t) :=
      isProbabilityMeasure_plantedPartialMeasure hk.π_nonneg hk.M_nonneg ha_pos
    let a := partialFirstMoment d n (d * n / 2) bk t
    let phi : RegPairing d n → ℝ := fun g =>
      ∑ σ : Fin n → Ω, ∑ τ : Fin n → Ω,
        if (∃ a b : Ω, η ≤ |empiricalOverlap σ τ a b -
            (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) b).re|)
        then partialGibbsProb bk g t σ * partialGibbsProb bk g t τ else 0
    have hphi_le1 : ∀ g, phi g ≤ 1 := fun g => by
      have hsum1 : ∑ σ : Fin n → Ω, partialGibbsProb bk g t σ = 1 := by
        simp only [partialGibbsProb, (hk.partialPartitionFn_pos g).ne', ↓reduceIte,
          ← Finset.sum_div]
        exact div_self (hk.partialPartitionFn_pos g).ne'
      have hgp_nn : ∀ σ, 0 ≤ partialGibbsProb bk g t σ := fun σ => by
        simp only [partialGibbsProb, (hk.partialPartitionFn_pos g).ne', ↓reduceIte]
        exact div_nonneg (hk.partialConfigWeight_nonneg g σ) (hk.partialPartitionFn_pos g).le
      calc phi g
          ≤ ∑ σ : Fin n → Ω, ∑ τ : Fin n → Ω,
              partialGibbsProb bk g t σ * partialGibbsProb bk g t τ :=
            Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun τ _ => by
              split_ifs
              · exact le_rfl
              · exact mul_nonneg (hgp_nn σ) (hgp_nn τ)
        _ = (∑ σ : Fin n → Ω, partialGibbsProb bk g t σ) *
              (∑ τ : Fin n → Ω, partialGibbsProb bk g t τ) := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        _ = 1 := by rw [hsum1, one_mul]
    have hphi_nn : ∀ g, 0 ≤ phi g := fun g =>
      Finset.sum_nonneg fun σ _ => Finset.sum_nonneg fun τ _ => by
        split_ifs
        · simp only [partialGibbsProb, (hk.partialPartitionFn_pos g).ne', ↓reduceIte]
          exact mul_nonneg (div_nonneg (hk.partialConfigWeight_nonneg g σ)
            (hk.partialPartitionFn_pos g).le)
            (div_nonneg (hk.partialConfigWeight_nonneg g τ) (hk.partialPartitionFn_pos g).le)
        · exact le_rfl
    have hq_rew : ∫ y, (∑ τ : Fin n → Ω,
          if (∃ a b : Ω, η ≤ |empiricalOverlap y.2 τ a b -
              (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) b).re|)
          then partialGibbsProb bk y.1 t τ else 0) ∂plantedMeasure d n bk t =
        (1 / a) * ∑ g : RegPairing d n,
          (cmMeasure d n).real {g} * partialPartitionFn bk g t * phi g := by
      rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      have hZ_ne : partialPartitionFn bk g t ≠ 0 := (hk.partialPartitionFn_pos g).ne'
      simp_rw [smul_eq_mul, plantedMeasure,
        plantedPartialMeasure_real_singleton hk.π_nonneg hk.M_nonneg ha_pos,
        cmPartialMeasure_max_eq_cmMeasure hadm.2.2]
      have hgp : ∀ σ, partialConfigWeight bk g t σ =
          partialPartitionFn bk g t * partialGibbsProb bk g t σ := fun σ => by
        simp only [partialGibbsProb, hZ_ne, ↓reduceIte, mul_div_cancel₀ _ hZ_ne]
      simp_rw [hgp, phi, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
      split_ifs <;> ring
    let Lset : Set (RegPairing d n) :=
      {g | -(cη / 2) * (n : ℝ) ≤ Real.log (partialPartitionFn bk g t)}
    have hsplit : ∫ g, phi g ∂cmMeasure d n ≤
        (cmMeasure d n).real Lsetᶜ + a * Real.exp ((cη / 2) * (n : ℝ)) *
          ((1 / a) * ∑ g : RegPairing d n,
            (cmMeasure d n).real {g} * partialPartitionFn bk g t * phi g) := by
      rw [integral_fintype Integrable.of_finite]
      have hmeas_Lc : (cmMeasure d n).real Lsetᶜ =
          ∑ g : RegPairing d n, if g ∈ Lsetᶜ then (cmMeasure d n).real {g} else 0 := by
        rw [← Finset.sum_filter, ← measureReal_finset_eq_sum_vrs]
        congr 1; ext g; simp
      rw [hmeas_Lc, show a * Real.exp ((cη / 2) * (n : ℝ)) *
          ((1 / a) * ∑ g : RegPairing d n,
            (cmMeasure d n).real {g} * partialPartitionFn bk g t * phi g) =
          ∑ g : RegPairing d n, (cmMeasure d n).real {g} *
            (Real.exp ((cη / 2) * (n : ℝ)) * partialPartitionFn bk g t) * phi g by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ => ?_
          calc a * Real.exp ((cη / 2) * (n : ℝ)) *
                (1 / a * ((cmMeasure d n).real {g} * partialPartitionFn bk g t * phi g))
              = (a * (1 / a)) * ((cmMeasure d n).real {g} *
                  (Real.exp ((cη / 2) * (n : ℝ)) * partialPartitionFn bk g t) * phi g) := by ring
            _ = (cmMeasure d n).real {g} *
                  (Real.exp ((cη / 2) * (n : ℝ)) * partialPartitionFn bk g t) * phi g := by
                rw [mul_one_div_cancel ha_pos.ne', one_mul],
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun g _ => ?_
      rw [smul_eq_mul]
      by_cases hgL : g ∈ Lset
      · have h1 : 1 ≤ Real.exp ((cη / 2) * (n : ℝ)) * partialPartitionFn bk g t := by
          rw [← Real.exp_log (hk.partialPartitionFn_pos g), ← Real.exp_add]
          exact (Real.exp_zero ▸ Real.exp_le_exp.mpr (by
            have : -(cη / 2) * (n : ℝ) ≤ Real.log (partialPartitionFn bk g t) := hgL
            linarith))
        have hnot : g ∉ Lsetᶜ := fun h => h hgL
        simp only [hnot, ↓reduceIte, zero_add]
        have hstep := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1 (measureReal_nonneg : 0 ≤ (cmMeasure d n).real {g}))
          (hphi_nn g)
        linarith
      · have hmem : g ∈ Lsetᶜ := hgL
        simp only [hmem, ↓reduceIte]
        have hnonneg : 0 ≤ (cmMeasure d n).real {g} *
            (Real.exp ((cη / 2) * (n : ℝ)) * partialPartitionFn bk g t) * phi g :=
          mul_nonneg (mul_nonneg measureReal_nonneg
            (mul_nonneg (Real.exp_pos _).le (hk.partialPartitionFn_pos g).le)) (hphi_nn g)
        have hle : (cmMeasure d n).real {g} * phi g ≤ (cmMeasure d n).real {g} := by
          simpa using mul_le_mul_of_nonneg_left (hphi_le1 g)
            (measureReal_nonneg : 0 ≤ (cmMeasure d n).real {g})
        linarith
    have hLc_bd : (cmMeasure d n).real Lsetᶜ ≤ 2 * Real.exp (-c' * (n : ℝ)) := by
      have hmn_abs : |(∫ τ, Real.log (partialPartitionFn bk τ t) ∂cmMeasure d n) / (n : ℝ)| <
          cη / 4 := by
        rw [Real.dist_eq, sub_zero] at hmn
        exact hmn
      have hμ_ge : -(cη / 4) * (n : ℝ) ≤
          ∫ τ, Real.log (partialPartitionFn bk τ t) ∂cmMeasure d n := by
        have := mul_le_mul_of_nonneg_right (abs_lt.mp hmn_abs).1.le hn_pos.le
        rwa [div_mul_cancel₀ _ hn_pos.ne'] at this
      have hsub : Lsetᶜ ⊆ {g | (cη / 4) * (n : ℝ) ≤ |Real.log (partialPartitionFn bk g t) -
          ∫ τ, Real.log (partialPartitionFn bk τ t) ∂cmMeasure d n|} := fun g hg => by
        have hlt : Real.log (partialPartitionFn bk g t) < -(cη / 2) * (n : ℝ) := not_le.mp hg
        exact (by linarith : (cη / 4) * (n : ℝ) ≤
          -(Real.log (partialPartitionFn bk g t) -
            ∫ τ, Real.log (partialPartitionFn bk τ t) ∂cmMeasure d n)).trans (neg_le_abs _)
      have hbd := htail_sw n hn1 hadm.2.2 ((cη / 4) * (n : ℝ)) (by positivity)
      rw [show -c_sw * ((cη / 4) * (n : ℝ)) ^ 2 / (n : ℝ) =
          -(c_sw * (cη / 4) ^ 2) * (n : ℝ) by field_simp [hn_pos.ne']] at hbd
      exact (measureReal_mono hsub).trans (hbd.trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
          have : c' ≤ c_sw * (cη / 4) ^ 2 := min_le_left _ _
          nlinarith)) (by norm_num)))
    have ha_le : a ≤ Real.exp ((cη / 4) * (n : ℝ)) := by
      have habs : |Real.log a / (n : ℝ)| < cη / 4 := by
        rw [Real.dist_eq, sub_zero] at hna
        exact hna
      have hhi : Real.log a ≤ (cη / 4) * (n : ℝ) := by
        have := mul_le_mul_of_nonneg_right (abs_lt.mp habs).2.le hn_pos.le
        rwa [div_mul_cancel₀ _ hn_pos.ne'] at this
      exact (Real.exp_log ha_pos).symm.trans_le (Real.exp_le_exp.mpr hhi)
    have hq_bd : a * Real.exp ((cη / 2) * (n : ℝ)) *
        ((1 / a) * ∑ g : RegPairing d n,
          (cmMeasure d n).real {g} * partialPartitionFn bk g t * phi g) ≤
        Real.exp (-c' * (n : ℝ)) := by
      rw [← hq_rew]
      calc a * Real.exp ((cη / 2) * (n : ℝ)) * _
          ≤ Real.exp ((cη / 4) * (n : ℝ)) * Real.exp ((cη / 2) * (n : ℝ)) *
              Real.exp (-cη * (n : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right ha_le (Real.exp_pos _).le) hqn
              (integral_nonneg fun _ => Finset.sum_nonneg fun τ _ => by
                split_ifs
                · simp only [partialGibbsProb, (hk.partialPartitionFn_pos _).ne', ↓reduceIte]
                  exact div_nonneg (hk.partialConfigWeight_nonneg _ τ)
                    (hk.partialPartitionFn_pos _).le
                · exact le_rfl)
              (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        _ = Real.exp (-(cη / 4) * (n : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-c' * (n : ℝ)) := Real.exp_le_exp.mpr (by
            have : c' ≤ cη / 4 := min_le_right _ _
            nlinarith)
    calc ∫ g, phi g ∂cmMeasure d n
        ≤ 2 * Real.exp (-c' * (n : ℝ)) + Real.exp (-c' * (n : ℝ)) := by linarith
      _ = 3 * Real.exp (-c' * (n : ℝ)) := by ring
      _ ≤ Real.exp (-(c' / 2) * (n : ℝ)) := by
            rw [show (3 : ℝ) = Real.exp (Real.log 3) from (Real.exp_log (by norm_num)).symm,
              ← Real.exp_add]
            exact Real.exp_le_exp.mpr (by linarith)
  -- Step 5: `IsReplicaSymmetric bk d t` via `isReplicaSymmetric_of_overlap_concentration`.
  have hrs : IsReplicaSymmetric bk d t := by
    have : Nonempty Ω := hk.nonempty
    refine isReplicaSymmetric_of_overlap_concentration bk hd t
      (Eventually.of_forall fun _ G σ => hk.normConfigWeight_re_nonneg G σ)
      (partitionFnPosWHP_of_eventually_forall bk t
        (Eventually.of_forall fun _ G => hk.normPartitionFn_re_pos G))
      (fun a b => (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) b).re) fun ε hε => ?_
    obtain ⟨c_ov, hc_ov, hcm_ev⟩ := hcm_overlap ε hε
    have hupper : Tendsto (fun n : ℕ => p₀⁻¹ * Real.exp (-c_ov * (n : ℝ)))
        (admissibleFilter d) (𝓝 0) := by
      have hexp0 : Tendsto (fun n : ℕ => Real.exp (-c_ov * (n : ℝ))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp <| by
          simpa [neg_mul] using Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc_ov)
            tendsto_natCast_atTop_atTop
      rw [admissibleFilter]
      simpa using (hexp0.mono_left inf_le_left).const_mul p₀⁻¹
    refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun G =>
      Finset.sum_nonneg fun σ _ => Finset.sum_nonneg fun τ _ => by
        split_ifs
        · exact mul_nonneg (gibbsProb_nonneg bk G t (hk.normConfigWeight_re_nonneg G) σ)
            (gibbsProb_nonneg bk G t (hk.normConfigWeight_re_nonneg G) τ)
        · exact le_rfl) ?_ hupper
    filter_upwards [hcm_ev, Filter.mem_inf_of_left hsimp_ev, hadm_ev] with n hcm_bd hsp hadm
    have hprob_cm : IsProbabilityMeasure (cmMeasure d n) := isProbabilityMeasure_cmMeasure hadm
    have hp_ge : p₀ ≤ (cmMeasure d n).real {σ | SimpleGraph.IsSimplePairing σ} := hsp hadm
    let X : RegPairing d n → ℝ := fun g => ∑ σ : Fin n → Ω, ∑ τ : Fin n → Ω,
      if (∃ a b : Ω, ε ≤ |empiricalOverlap σ τ a b -
          (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) b).re|)
      then partialGibbsProb bk g t σ * partialGibbsProb bk g t τ else 0
    have hXY : ∀ g : RegPairing d n, SimpleGraph.IsSimplePairing g →
        X g = ∑ σ : Fin n → Ω, ∑ τ : Fin n → Ω,
          if (∃ a b : Ω, ε ≤ |empiricalOverlap σ τ a b -
              (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) b).re|)
          then gibbsProb bk (SimpleGraph.pairingToSimpleGraph g) t σ *
            gibbsProb bk (SimpleGraph.pairingToSimpleGraph g) t τ else 0 := fun g hgS => by
      have hgp : ∀ σ : Fin n → Ω,
          partialGibbsProb bk g t σ = gibbsProb bk (SimpleGraph.pairingToSimpleGraph g) t σ :=
        fun σ => by
          simp only [partialGibbsProb, gibbsProb,
            ← normPartitionFnPairing_eq_of_isSimplePairing bk hgS (t : ℂ),
            ← normConfigWeightPairing_eq_of_isSimplePairing bk hgS (t : ℂ),
            ← partialPartitionFn_eq_normPartitionFnPairing_re bk hgS.isPairing hk.P_real,
            ← partialConfigWeight_eq_normConfigWeightPairing_re bk hgS.isPairing hk.P_real]
      exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => by
        split_ifs <;> simp [hgp]
    have hX_nn : ∀ g, 0 ≤ X g := fun g =>
      Finset.sum_nonneg fun σ _ => Finset.sum_nonneg fun τ _ => by
        split_ifs
        · simp only [partialGibbsProb, (hk.partialPartitionFn_pos g).ne', ↓reduceIte]
          exact mul_nonneg
            (div_nonneg (hk.partialConfigWeight_nonneg g σ) (hk.partialPartitionFn_pos g).le)
            (div_nonneg (hk.partialConfigWeight_nonneg g τ) (hk.partialPartitionFn_pos g).le)
        · exact le_rfl
    rw [integral_rrg_eq_integral_cond_simple hXY, ProbabilityTheory.cond, integral_smul_measure,
      ENNReal.toReal_inv, smul_eq_mul]
    have hrest : ∫ g, X g ∂(cmMeasure d n).restrict {σ | SimpleGraph.IsSimplePairing σ} ≤
        ∫ g, X g ∂cmMeasure d n := by
      rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
      refine Finset.sum_le_sum fun g _ => ?_
      rw [smul_eq_mul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (by
          rw [Measure.real, Measure.real, Measure.restrict_apply MeasurableSet.of_discrete]
          exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_left))
        (hX_nn g)
    have hPA_eq : ((cmMeasure d n) {σ | SimpleGraph.IsSimplePairing σ}).toReal =
        (cmMeasure d n).real {σ | SimpleGraph.IsSimplePairing σ} := rfl
    rw [hPA_eq]
    exact (mul_le_mul (inv_anti₀ hp₀ hp_ge) (hrest.trans hcm_bd)
      (integral_nonneg hX_nn) (inv_nonneg.mpr hp₀.le))
  exact ⟨hmean_zero, hprob_cm_zero, hthermo, hcm_overlap, hrs⟩

/-- Gaussian switching concentration for `log (partialPartitionFn (hardcoreKernel d) g α)` under
`cmMeasure d n` (`d ≥ 1`, `α ∈ (0, 1/2)`). -/
theorem cm_log_partialPartitionFn_concentration_hardcore {d : ℕ} (hd : 1 ≤ d) {α : ℝ}
    (hα : 0 < α) (hα2 : α < 1 / 2) :
    ∃ c > 0, ∀ n ≥ 1, Even (d * n) → ∀ u ≥ 0,
      (cmMeasure d n).real {g | u ≤ |Real.log (partialPartitionFn (hardcoreKernel d) g α) -
          ∫ τ, Real.log (partialPartitionFn (hardcoreKernel d) τ α) ∂cmMeasure d n|} ≤
        2 * Real.exp (-c * u ^ 2 / (n : ℝ)) := by
  have h1α : 0 < 1 - α := by linarith
  have h12α : 0 < 1 - 2 * α := by linarith
  let lam : ℝ := α * (1 - α) ^ (d - 1) / (1 - 2 * α) ^ d
  have hlam : 0 < lam := by positivity
  obtain ⟨⟨c, hc, hconc⟩, _⟩ := regular_logz_concentration hd (q := 2) (by omega) hlam
    (β := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨c, hc, fun n hn heven u hu => ?_⟩
  have hj : 2 * (d * n / 2) ≤ d * n := by rcases heven with ⟨k, hk'⟩; omega
  have hcm_eq : cmPartialMeasure d n (d * n / 2) = cmMeasure d n :=
    cmPartialMeasure_max_eq_cmMeasure heven
  have hprob : IsProbabilityMeasure (cmMeasure d n) := by
    rw [← hcm_eq]; exact isProbabilityMeasure_cmPartialMeasure hj
  have hk := safeBetheKernel_hardcore d hα hα2
  have hlamC : hardcoreFugacity d (α : ℂ) = (lam : ℂ) := by
    simp only [hardcoreFugacity, lam]; push_cast; rfl
  have hφ_im : ((hardcoreKernel d).φ (α : ℂ)).im = 0 := by
    simp only [hardcoreKernel, hardcorePhi, Complex.sub_im, Complex.mul_im,
      Complex.div_im, Complex.natCast_re, Complex.natCast_im]
    rw [show (1 : ℂ) - (α : ℂ) = ((1 - α : ℝ) : ℂ) by push_cast; rfl,
      show (1 : ℂ) - 2 * (α : ℂ) = ((1 - 2 * α : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log h1α.le, ← Complex.ofReal_log h12α.le]
    simp
  let shift : ℝ := (n : ℝ) * ((hardcoreKernel d).φ (α : ℂ)).re
  have hshift : ∀ g : RegPairing d n, SimpleGraph.IsPairing g →
      Real.log (hardcorePartitionFnPairing g (lam : ℂ)).re =
        shift + Real.log (partialPartitionFn (hardcoreKernel d) g α) := fun g hg => by
    have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
    have h1αC : (1 : ℂ) - (α : ℂ) ≠ 0 := by exact_mod_cast h1α.ne'
    have h2αC : (1 : ℂ) - 2 * (α : ℂ) ≠ 0 := by exact_mod_cast h12α.ne'
    have hcan := hardcoreZPairing_eq_canonical hd hg hαC h1αC h2αC
    rw [hardcoreZPairing, hlamC, canonicalPartitionFnPairing, Fintype.card_fin] at hcan
    have hC_pow : (hardcoreKernel d).C (α : ℂ) ^ n = ((Real.exp shift : ℝ) : ℂ) := by
      have hφ_eq : (hardcoreKernel d).φ (α : ℂ) = (((hardcoreKernel d).φ (α : ℂ)).re : ℂ) :=
        Complex.ext rfl hφ_im
      rw [BetheKernel.C, hφ_eq, ← Complex.ofReal_exp, ← Complex.ofReal_pow, ← Real.exp_nat_mul]
    have hre : (hardcorePartitionFnPairing g (lam : ℂ)).re =
        Real.exp shift * partialPartitionFn (hardcoreKernel d) g α := by
      rw [hcan, hC_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        ← partialPartitionFn_eq_normPartitionFnPairing_re (hardcoreKernel d) hg hk.P_real]
    rw [hre, Real.log_mul (Real.exp_pos _).ne' (hk.partialPartitionFn_pos g).ne', Real.log_exp]
  have hsupp : ∀ g : RegPairing d n, (cmMeasure d n).real {g} ≠ 0 → SimpleGraph.IsPairing g := by
    intro g hg
    by_contra hnot
    apply hg
    rw [cmMeasure, SimpleGraph.configPairingMeasure_def, Measure.real,
      Finset.uniformOn_coe_finset_apply_singleton]
    simp [SimpleGraph.mem_pairingFinset, hnot]
  have hint_eq : (∫ τ, Real.log (hardcorePartitionFnPairing τ (lam : ℂ)).re ∂cmMeasure d n) =
      shift + ∫ τ, Real.log (partialPartitionFn (hardcoreKernel d) τ α) ∂cmMeasure d n := by
    have hsum1 : ∑ τ : RegPairing d n, (cmMeasure d n).real {τ} = 1 := by simp
    rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
    have h1 : ∑ τ : RegPairing d n, (cmMeasure d n).real {τ} •
          Real.log (hardcorePartitionFnPairing τ (lam : ℂ)).re =
        ∑ τ : RegPairing d n, (cmMeasure d n).real {τ} *
          (shift + Real.log (partialPartitionFn (hardcoreKernel d) τ α)) :=
      Finset.sum_congr rfl fun τ _ => by
        rw [smul_eq_mul]
        by_cases h0 : (cmMeasure d n).real {τ} = 0
        · simp [h0]
        · rw [hshift τ (hsupp τ h0)]
    rw [h1]
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum1, one_mul, smul_eq_mul]
  have hmeas_eq : (cmMeasure d n).real {g | u ≤
        |Real.log (partialPartitionFn (hardcoreKernel d) g α) -
          ∫ τ, Real.log (partialPartitionFn (hardcoreKernel d) τ α) ∂cmMeasure d n|} =
      (cmMeasure d n).real {g | u ≤
        |Real.log (hardcorePartitionFnPairing g (lam : ℂ)).re -
          ∫ τ, Real.log (hardcorePartitionFnPairing τ (lam : ℂ)).re ∂cmMeasure d n|} := by
    let P1 : RegPairing d n → Prop := fun g => u ≤
      |Real.log (partialPartitionFn (hardcoreKernel d) g α) -
        ∫ τ, Real.log (partialPartitionFn (hardcoreKernel d) τ α) ∂cmMeasure d n|
    let P2 : RegPairing d n → Prop := fun g => u ≤
      |Real.log (hardcorePartitionFnPairing g (lam : ℂ)).re -
        ∫ τ, Real.log (hardcorePartitionFnPairing τ (lam : ℂ)).re ∂cmMeasure d n|
    have hs1 : {g | P1 g} = ((Finset.univ.filter fun g => P1 g) : Set (RegPairing d n)) := by
      ext g; simp
    have hs2 : {g | P2 g} = ((Finset.univ.filter fun g => P2 g) : Set (RegPairing d n)) := by
      ext g; simp
    change (cmMeasure d n).real {g | P1 g} = (cmMeasure d n).real {g | P2 g}
    rw [hs1, hs2, measureReal_finset_eq_sum_vrs, measureReal_finset_eq_sum_vrs,
      Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases h0 : (cmMeasure d n).real {g} = 0
    · simp [h0]
    · have hP : SimpleGraph.IsPairing g := hsupp g h0
      have hiff : P1 g ↔ P2 g := by
        simp only [P1, P2, hshift g hP, hint_eq, add_sub_add_left_eq_sub]
      simp [hiff]
  rw [hmeas_eq]
  exact hconc n hn u hu

/-- Taking the logarithm of the Potts canonical identity on a pairing separates
the deterministic Bethe term from the logarithm of the normalized partition function. -/
theorem potts_log_pairing_eq_shift {d n q : ℕ} (hq : 2 ≤ q) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (g : RegPairing d n) (hg : SimpleGraph.IsPairing g) :
    Real.log (pottsPartitionFnPairing g q (β : ℂ)).re =
      (n : ℝ) * (pottsPhi d q (β : ℂ)).re +
        Real.log (partialPartitionFn (pottsKernel d q) g β) := by
  have hk := safeBetheKernel_potts d hq hβ0 hβ1
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hdenR : (0 : ℝ) < (q : ℝ) - 1 + β := by linarith
  have hdenC : (q : ℂ) - 1 + (β : ℂ) ≠ 0 := by exact_mod_cast hdenR.ne'
  have hφ_im : ((pottsKernel d q).φ (β : ℂ)).im = 0 := by
    simp only [pottsKernel, pottsPhi]
    have hq_im : (Complex.log (q : ℂ)).im = 0 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (by linarith : (0 : ℝ) ≤ (q : ℝ)),
        Complex.ofReal_im]
    rw [show (((q : ℂ) - 1 + (β : ℂ)) / (q : ℂ)) =
          ((((q : ℝ) - 1 + β) / (q : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log (by positivity : (0 : ℝ) ≤ ((q : ℝ) - 1 + β) / (q : ℝ))]
    simp [hq_im]
  let shift : ℝ := (n : ℝ) * ((pottsKernel d q).φ (β : ℂ)).re
  have hcan := pottsPartitionFnPairing_eq_canonical (d := d) (by omega) hg hdenC
  rw [canonicalPartitionFnPairing, Fintype.card_fin] at hcan
  have hC_pow : (pottsKernel d q).C (β : ℂ) ^ n = ((Real.exp shift : ℝ) : ℂ) := by
    have hφ_eq : (pottsKernel d q).φ (β : ℂ) = (((pottsKernel d q).φ (β : ℂ)).re : ℂ) :=
      Complex.ext rfl hφ_im
    rw [BetheKernel.C, hφ_eq, ← Complex.ofReal_exp, ← Complex.ofReal_pow, ← Real.exp_nat_mul]
  have hre : (pottsPartitionFnPairing g q (β : ℂ)).re =
      Real.exp shift * partialPartitionFn (pottsKernel d q) g β := by
    rw [hcan, hC_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      ← partialPartitionFn_eq_normPartitionFnPairing_re (pottsKernel d q) hg hk.P_real]
  change _ = shift + _
  rw [hre, Real.log_mul (Real.exp_pos _).ne' (hk.partialPartitionFn_pos g).ne', Real.log_exp]

/-- Gaussian switching concentration for `log (partialPartitionFn (pottsKernel d q) g β)` under
`cmMeasure d n` (`d ≥ 1`, `q ≥ 2`, `β ∈ (0, 1]`). -/
theorem cm_log_partialPartitionFn_concentration_potts {d q : ℕ} (hd : 1 ≤ d) (hq : 2 ≤ q) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ∃ c > 0, ∀ n ≥ 1, Even (d * n) → ∀ u ≥ 0,
      (cmMeasure d n).real {g | u ≤ |Real.log (partialPartitionFn (pottsKernel d q) g β) -
          ∫ τ, Real.log (partialPartitionFn (pottsKernel d q) τ β) ∂cmMeasure d n|} ≤
        2 * Real.exp (-c * u ^ 2 / (n : ℝ)) := by
  by_cases hβeq1 : β = 1
  · subst hβeq1
    refine ⟨1, one_pos, fun n hn heven u hu => ?_⟩
    have hj : 2 * (d * n / 2) ≤ d * n := by rcases heven with ⟨k, hk'⟩; omega
    have hcm_eq : cmPartialMeasure d n (d * n / 2) = cmMeasure d n :=
      cmPartialMeasure_max_eq_cmMeasure heven
    have hprob : IsProbabilityMeasure (cmMeasure d n) := by
      rw [← hcm_eq]; exact isProbabilityMeasure_cmPartialMeasure hj
    have hconst : ∀ g : RegPairing d n, partialPartitionFn (pottsKernel d q) g 1 = 1 := fun g => by
      have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
      have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hdenC : (q : ℂ) - 1 + (1 : ℂ) ≠ 0 := by simpa using hqC
      have hπ : ∀ a : Fin q, ((pottsKernel d q).π (1 : ℂ) a).re = 1 / (q : ℝ) := fun a => by
        rw [pottsKernel_π d (by omega) hdenC a]
        rw [show (1 : ℂ) / (q : ℂ) = ((1 / (q : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
      have hM : ∀ a b : Fin q, ((pottsKernel d q).M (1 : ℂ) a b).re = 1 := fun a b => by
        rw [pottsKernel_M d (by omega) hdenC a b]
        simp only [ite_self, mul_one, sub_add_cancel, div_self hqC, Complex.one_re]
      have hE : ∀ σ : Fin n → Fin q, partialEdgeWeight (pottsKernel d q) g 1 σ = 1 := fun σ =>
        Finset.prod_eq_one fun e _ => by
          induction e using Sym2.ind with | _ x y => simpa using hM (σ x.1) (σ y.1)
      simp only [partialPartitionFn, partialConfigWeight, Complex.ofReal_one]
      simp_rw [hE, mul_one, hπ]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.sum_const, Fintype.card_fun, nsmul_eq_mul, Nat.cast_pow, one_div, inv_pow,
        mul_inv_cancel₀ (pow_ne_zero n hqR.ne')]
    have hzero : ∀ g : RegPairing d n,
        Real.log (partialPartitionFn (pottsKernel d q) g 1) = 0 := fun g => by
      rw [hconst g, Real.log_one]
    simp only [hzero, integral_zero, sub_zero, abs_zero]
    by_cases hu0 : u = 0
    · subst hu0
      calc (cmMeasure d n).real {g | (0 : ℝ) ≤ 0}
          ≤ (cmMeasure d n).real Set.univ := measureReal_mono (Set.subset_univ _)
        _ = 1 := probReal_univ
        _ ≤ 2 * Real.exp (-1 * 0 ^ 2 / (n : ℝ)) := by norm_num
    · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      have hempty : {g : RegPairing d n | u ≤ (0 : ℝ)} = ∅ := by
        ext g; simp [not_le.mpr hu_pos]
      rw [hempty, measureReal_empty]
      positivity
  · obtain ⟨_, ⟨c, hc, hconc⟩⟩ := regular_logz_concentration hd (q := q) (by omega)
      (lam := 1) one_pos hβ0 hβeq1
    refine ⟨c, hc, fun n hn heven u hu => ?_⟩
    have hj : 2 * (d * n / 2) ≤ d * n := by rcases heven with ⟨k, hk'⟩; omega
    have hcm_eq : cmPartialMeasure d n (d * n / 2) = cmMeasure d n :=
      cmPartialMeasure_max_eq_cmMeasure heven
    have hprob : IsProbabilityMeasure (cmMeasure d n) := by
      rw [← hcm_eq]; exact isProbabilityMeasure_cmPartialMeasure hj
    let shift : ℝ := (n : ℝ) * (pottsPhi d q (β : ℂ)).re
    have hshift := potts_log_pairing_eq_shift (d := d) (n := n) hq hβ0 hβ1
    have hsupp : ∀ g : RegPairing d n, (cmMeasure d n).real {g} ≠ 0 → SimpleGraph.IsPairing g := by
      intro g hg
      by_contra hnot
      apply hg
      rw [cmMeasure, SimpleGraph.configPairingMeasure_def, Measure.real,
        Finset.uniformOn_coe_finset_apply_singleton]
      simp [SimpleGraph.mem_pairingFinset, hnot]
    have hint_eq : (∫ τ, Real.log (pottsPartitionFnPairing τ q (β : ℂ)).re ∂cmMeasure d n) =
        shift + ∫ τ, Real.log (partialPartitionFn (pottsKernel d q) τ β) ∂cmMeasure d n := by
      have hsum1 : ∑ τ : RegPairing d n, (cmMeasure d n).real {τ} = 1 := by simp
      rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
      have h1 : ∑ τ : RegPairing d n, (cmMeasure d n).real {τ} •
            Real.log (pottsPartitionFnPairing τ q (β : ℂ)).re =
          ∑ τ : RegPairing d n, (cmMeasure d n).real {τ} *
            (shift + Real.log (partialPartitionFn (pottsKernel d q) τ β)) :=
        Finset.sum_congr rfl fun τ _ => by
          rw [smul_eq_mul]
          by_cases h0 : (cmMeasure d n).real {τ} = 0
          · simp [h0]
          · rw [hshift τ (hsupp τ h0)]
      rw [h1]
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum1, one_mul, smul_eq_mul]
    have hmeas_eq : (cmMeasure d n).real {g | u ≤
          |Real.log (partialPartitionFn (pottsKernel d q) g β) -
            ∫ τ, Real.log (partialPartitionFn (pottsKernel d q) τ β) ∂cmMeasure d n|} =
        (cmMeasure d n).real {g | u ≤
          |Real.log (pottsPartitionFnPairing g q (β : ℂ)).re -
            ∫ τ, Real.log (pottsPartitionFnPairing τ q (β : ℂ)).re ∂cmMeasure d n|} := by
      let P1 : RegPairing d n → Prop := fun g => u ≤
        |Real.log (partialPartitionFn (pottsKernel d q) g β) -
          ∫ τ, Real.log (partialPartitionFn (pottsKernel d q) τ β) ∂cmMeasure d n|
      let P2 : RegPairing d n → Prop := fun g => u ≤
        |Real.log (pottsPartitionFnPairing g q (β : ℂ)).re -
          ∫ τ, Real.log (pottsPartitionFnPairing τ q (β : ℂ)).re ∂cmMeasure d n|
      have hs1 : {g | P1 g} = ((Finset.univ.filter fun g => P1 g) : Set (RegPairing d n)) := by
        ext g; simp
      have hs2 : {g | P2 g} = ((Finset.univ.filter fun g => P2 g) : Set (RegPairing d n)) := by
        ext g; simp
      change (cmMeasure d n).real {g | P1 g} = (cmMeasure d n).real {g | P2 g}
      rw [hs1, hs2, measureReal_finset_eq_sum_vrs, measureReal_finset_eq_sum_vrs,
        Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun g _ => ?_
      by_cases h0 : (cmMeasure d n).real {g} = 0
      · simp [h0]
      · have hP : SimpleGraph.IsPairing g := hsupp g h0
        have hiff : P1 g ↔ P2 g := by
          simp only [P1, P2, hshift g hP, hint_eq, shift, add_sub_add_left_eq_sub]
        simp [hiff]
    rw [hmeas_eq]
    exact hconc n hn u hu

end VariationalRSConverse

end Papers.arxiv_2610_40510
