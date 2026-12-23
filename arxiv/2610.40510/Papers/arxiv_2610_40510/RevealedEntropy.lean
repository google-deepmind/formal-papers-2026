module

/-
Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0).
-/

public import Papers.arxiv_2610_40510.GraphTruncationRSSC
public import Papers.arxiv_2610_40510.RevealedEntropyCavity
public import Papers.arxiv_2610_40510.RevealedEntropyOverlap

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Revealed Entropy Upper Bound (Lemma 4.20) and Exponential Overlap (Lemma 5.6)

Assembles the main planted-model entropy and two-replica overlap theorems of Chen–Wang–Zhang,
*Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold*
(arXiv:2610.40510v2):

1. **Lemma 4.20 (`lem:revealed-entropy-bound`, Eq. `eq:planted-free-energy-bound`)**:
   `eventually_planted_pinnedLogLik_div_le`, `lemma_4_20_revealed_entropy_bound`, and the `s = 0`
   KL-divergence corollary (`partialFirstMoment_log_div_n_tendsto_zero`,
   `planted_kl_div_n_tendsto_zero`) used in Lemma 4.16. The version without uniqueness
   of the maximizer also gives the equality case of Lemma A.4.
2. **Lemma 5.6 (`lem:exponential-overlap`, Section 5.2)**:
   `lemma_5_6_exponential_overlap`, its concrete instantiations `hardcore_planted_overlap_exp`
   and `potts_planted_overlap_exp` matching `PlantedOverlapExpHyp`, and the one-replica bridge
   `planted_one_replica_overlap_of_PlantedOverlapExpHyp`.
3. **Explicit-rate overlap builder**: `plantedRevealProd` and `overlap_exp_bound_of_params`,
   consumed by `RevealedEntropyUniform` to prove `PottsUniformOverlapExpHyp` near the coloring
   endpoint `β = 0`.
-/

public section

namespace Papers.arxiv_2610_40510

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal Finset ProbabilityTheory

/-! ### 1. Lemma 4.20 (`lem:revealed-entropy-bound`) and `s = 0` KL Corollary -/

section Lemma420

/-- Joint planted-and-reveal law `ℚ_n ⊗ Ber(s)^n` equipped with the standard product measurable
structure (`MeasurableSpace.pi` on spin configurations `Fin n → Ω`). -/
@[expose] noncomputable def plantedRevealProd (d n : ℕ) {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] (bk : BetheKernel Ω) (t s : ℝ) :
    Measure ((RegPairing d n × (Fin n → Ω)) × (Fin n → Bool)) :=
  (plantedMeasure d n bk t).prod (revealMeasure n s)

theorem isProbabilityMeasure_plantedRevealProd {d n : ℕ} {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] {bk : BetheKernel Ω} {t s : ℝ}
    (hk : SafeBetheKernel bk t) (ha : 0 < partialFirstMoment d n (d * n / 2) bk t)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    IsProbabilityMeasure (plantedRevealProd d n bk t s) := by
  have : IsProbabilityMeasure (plantedMeasure d n bk t) :=
    isProbabilityMeasure_plantedPartialMeasure hk.π_nonneg hk.M_nonneg ha
  have : IsProbabilityMeasure (revealMeasure n s) := isProbabilityMeasure_revealMeasure n hs0 hs1
  unfold plantedRevealProd; infer_instance

theorem tendsto_log_add_one_div_nat :
    Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    h1.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h3 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hadd : Tendsto (fun n : ℕ => (1 : ℝ) + (n : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
    refine hadd.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]
  simpa using (h2.mul h3).congr' (by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn1])

/-- **Asymptotic upper bound on revealed log-likelihood (Lemma 4.20, Eq. 29)**:
for any `d ≥ 1`, `SafeBetheKernel bk t`, `s ∈ [0, 1]`, and `ε > 0`, eventually
`n⁻¹ 𝔼_{ℚ_n ⊗ Ber(s)^n}[ℓ_s] ≤ maxRevealedBethe bk d t s + ε`. -/
theorem eventually_planted_pinnedLogLik_div_le {d : ℕ} (hd : 1 ≤ d)
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {bk : BetheKernel Ω} {t s ε : ℝ} (hk : SafeBetheKernel bk t)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hε : 0 < ε) :
    ∃ N : ℕ, 4 ≤ N ∧ ∀ n : ℕ, N ≤ n → Even (d * n) →
      let P := plantedRevealProd d n bk t s
      (1 / (n : ℝ)) * ∫ x, pinnedLogLik bk t (x.1.1, x.1.2, x.2) ∂P ≤
        maxRevealedBethe bk d t s + ε := by
  obtain ⟨N₁, _, hFE⟩ := eventually_planted_pinnedFreeEnergy_le hd hk hs0 hs1
    (ε := ε / 2) (half_pos hε)
  obtain ⟨C, hC, n₀, _, hlog_a⟩ := abs_log_cmFirstMoment_le hd hk
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (tendsto_log_add_one_div_nat.eventually
    (gt_mem_nhds (show (0 : ℝ) < (ε / 2) / C by positivity)))
  refine ⟨max (max N₁ n₀) (max N₂ 4), by omega, fun n hn heven => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have h2j : 2 * (d * n / 2) ≤ d * n := by rcases heven with ⟨k, hk'⟩; omega
  obtain ⟨ha_pos_cm, ha_abs_cm⟩ := hlog_a n (by omega) heven
  have ha_eq : partialFirstMoment d n (d * n / 2) bk t = (cmFirstMoment d n bk (t : ℂ)).re :=
    partialFirstMoment_max_eq_cmFirstMoment_re heven bk hk.P_real
  have ha_pos : 0 < partialFirstMoment d n (d * n / 2) bk t := ha_eq ▸ ha_pos_cm
  have ha_abs : |Real.log (partialFirstMoment d n (d * n / 2) bk t)| ≤
      C * Real.log ((n : ℝ) + 1) := ha_eq ▸ ha_abs_cm
  have hq_prob : IsProbabilityMeasure (plantedMeasure d n bk t) :=
    isProbabilityMeasure_plantedPartialMeasure hk.π_nonneg hk.M_nonneg ha_pos
  have hr_prob : IsProbabilityMeasure (revealMeasure n s) :=
    isProbabilityMeasure_revealMeasure n hs0 hs1
  let P := (plantedMeasure d n bk t).prod (revealMeasure n s)
  have hsplit : ∫ x, pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2) ∂P =
      (∫ x, pinnedLogLik bk t (x.1.1, x.1.2, x.2) ∂P) +
      ∫ y, Real.log (partialPartitionFn bk y.1 t) ∂plantedMeasure d n bk t := by
    have hpt : ∀ x : (RegPairing d n × (Fin n → Ω)) × (Fin n → Bool),
        pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2) =
          pinnedLogLik bk t (x.1.1, x.1.2, x.2) + Real.log (partialPartitionFn bk x.1.1 t) :=
      fun x => by unfold pinnedLogLik; ring
    simp_rw [hpt]
    rw [integral_add Integrable.of_finite Integrable.of_finite,
      MeasureTheory.integral_prod (fun x : (RegPairing d n × (Fin n → Ω)) × (Fin n → Bool) =>
        Real.log (partialPartitionFn bk x.1.1 t)) Integrable.of_finite]
    simp_rw [integral_const, probReal_univ, one_smul]
  have hkl : Real.log (partialFirstMoment d n (d * n / 2) bk t) ≤
      ∫ y, Real.log (partialPartitionFn bk y.1 t) ∂plantedMeasure d n bk t :=
    kl_planted_log_partialPartitionFn_ge h2j hk ha_pos
  have hFE_n := hFE n (by omega) heven
  have hlog_small : -Real.log (partialFirstMoment d n (d * n / 2) bk t) / (n : ℝ) ≤ ε / 2 := by
    have h1 : -Real.log (partialFirstMoment d n (d * n / 2) bk t) ≤ C * Real.log ((n : ℝ) + 1) := by
      linarith [(abs_le.mp ha_abs).1]
    have h2 := hN₂ n (by omega)
    have h3 : C * (Real.log ((n : ℝ) + 1) / (n : ℝ)) < ε / 2 := by
      have := mul_lt_mul_of_pos_left h2 hC
      rwa [mul_div_cancel₀ _ hC.ne'] at this
    calc -Real.log (partialFirstMoment d n (d * n / 2) bk t) / (n : ℝ)
        ≤ (C * Real.log ((n : ℝ) + 1)) / (n : ℝ) := div_le_div_of_nonneg_right h1 hn_pos.le
      _ = C * (Real.log ((n : ℝ) + 1) / (n : ℝ)) := mul_div_assoc _ _ _
      _ ≤ ε / 2 := h3.le
  have hdiv_le : (1 / (n : ℝ)) * ∫ x, pinnedLogLik bk t (x.1.1, x.1.2, x.2) ∂P ≤
      (∫ x, pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2) ∂P) / (n : ℝ) +
        (-Real.log (partialFirstMoment d n (d * n / 2) bk t)) / (n : ℝ) := by
    rw [one_div, ← div_eq_inv_mul, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hn_pos.le
    linarith
  dsimp only [plantedRevealProd]
  linarith

/-- **Lemma 4.20 (`lem:revealed-entropy-bound`, Section 4.3, Eq. 29)**:
for any `d ≥ 1`, `SafeBetheKernel bk t`, and `s ∈ [0, 1]`, combines:
(1) `|log a_n(t)| = O(log(n + 1))`,
(2) exponential upper-tail concentration of `ℓ_s` under `ℚ_n ⊗ Ber(s)^n`, and
(3) the asymptotic upper bound `n⁻¹ 𝔼[log 𝒵_G + ℓ_s] ≤ maxRevealedBethe + ε` and
    `n⁻¹ 𝔼[ℓ_s] ≤ maxRevealedBethe + ε`. -/
theorem lemma_4_20_revealed_entropy_bound {d : ℕ} (hd : 1 ≤ d)
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {bk : BetheKernel Ω} {t s : ℝ} (hk : SafeBetheKernel bk t)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → Even (d * n) →
      0 < (cmFirstMoment d n bk (t : ℂ)).re ∧
      |Real.log (cmFirstMoment d n bk (t : ℂ)).re| ≤ C * Real.log ((n : ℝ) + 1)) ∧
    (∀ b : ℝ, 0 < b → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → Even (d * n) →
      let P := plantedRevealProd d n bk t s
      P.real {x | b * (n : ℝ) < pinnedLogLik bk t (x.1.1, x.1.2, x.2) -
        ∫ z, pinnedLogLik bk t (z.1.1, z.1.2, z.2) ∂P} ≤ Real.exp (-c * (n : ℝ))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 4 ≤ N ∧ ∀ n : ℕ, N ≤ n → Even (d * n) →
      let P := plantedRevealProd d n bk t s
      (1 / (n : ℝ)) * ∫ x, pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2) ∂P ≤
        maxRevealedBethe bk d t s + ε ∧
      (1 / (n : ℝ)) * ∫ x, pinnedLogLik bk t (x.1.1, x.1.2, x.2) ∂P ≤
        maxRevealedBethe bk d t s + ε) := by
  refine ⟨abs_log_cmFirstMoment_le hd hk, fun b hb => pinnedLogLik_exp_tail hd hk hs0 hs1 hb,
    fun ε hε => ?_⟩
  obtain ⟨N₁, _, hFE⟩ := eventually_planted_pinnedFreeEnergy_le hd hk hs0 hs1 hε
  obtain ⟨N₂, _, hLL⟩ := eventually_planted_pinnedLogLik_div_le hd hk hs0 hs1 hε
  refine ⟨max (max N₁ N₂) 4, by omega, fun n hn heven => ?_⟩
  have h1 := hFE n (by omega) heven
  have h2 := hLL n (by omega) heven
  exact ⟨by simpa [plantedRevealProd, one_div, div_eq_inv_mul] using h1, h2⟩

/-- Subexponentiality `log a_n(t) / n → 0` along `admissibleFilter d` under `SafeBetheKernel`. -/
theorem partialFirstMoment_log_div_n_tendsto_zero {d : ℕ} (hd : 1 ≤ d)
    {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t) :
    Tendsto (fun n : ℕ => Real.log (partialFirstMoment d n (d * n / 2) bk t) / (n : ℝ))
      (admissibleFilter d) (𝓝 0) := by
  obtain ⟨C, hC, n₀, _, hlog⟩ := abs_log_cmFirstMoment_le hd hk
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (tendsto_log_add_one_div_nat.eventually
    (gt_mem_nhds (show (0 : ℝ) < ε / C by positivity)))
  filter_upwards [Filter.mem_inf_of_left (Filter.eventually_ge_atTop (max (max n₀ N₁) 1)),
    Filter.mem_inf_of_right (Filter.mem_principal_self {n | AdmissibleN d n})] with n hn hadm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha_eq : partialFirstMoment d n (d * n / 2) bk t = (cmFirstMoment d n bk (t : ℂ)).re :=
    partialFirstMoment_max_eq_cmFirstMoment_re hadm.2.2 bk hk.P_real
  have habs := (hlog n (by omega) hadm.2.2).2
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hn_pos, ha_eq]
  have h1 : |Real.log (cmFirstMoment d n bk (t : ℂ)).re| / (n : ℝ) ≤
      C * (Real.log ((n : ℝ) + 1) / (n : ℝ)) := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right habs hn_pos.le
  have h2 : C * (Real.log ((n : ℝ) + 1) / (n : ℝ)) < ε := by
    have := mul_lt_mul_of_pos_left (hN₁ n (by omega)) hC
    rwa [mul_div_cancel₀ _ hC.ne'] at this
  linarith

/-- At zero reveal density, variational nonpositivity suffices for sublinear planted
relative entropy. This includes parameter values with several maximizers. -/
theorem planted_kl_div_n_tendsto_zero_of_variational {d : ℕ} (hd : 1 ≤ d)
    {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t)
    (hvar : IsVariationalRS bk d t) :
    Tendsto (fun n : ℕ =>
        ((∫ y, Real.log (partialPartitionFn bk y.1 t) ∂plantedMeasure d n bk t) -
          Real.log (partialFirstMoment d n (d * n / 2) bk t)) / (n : ℝ))
      (admissibleFilter d) (𝓝 0) := by
  classical
  have : Nonempty Ω := hk.nonempty
  have hmax0 : maxRevealedBethe bk d t 0 = 0 := by
    refine le_antisymm ?_ (maxRevealedBethe_nonneg hk d 0)
    obtain ⟨ν₀, hν₀_mem, _, hmax_eq⟩ := exists_maximizer_revealedBetheFunctional hk d 0
    rw [hmax_eq]
    have hrew : revealedBetheFunctional bk d t 0 ν₀ = betheFunctionalInt bk d t ν₀ := by
      simp [revealedBetheFunctional]
    rw [hrew]
    simpa only [betheFunctional_natCast] using hvar ν₀ hν₀_mem
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N₁, _, hFE0⟩ := eventually_planted_pinnedFreeEnergy_le hd hk (s := 0) le_rfl zero_le_one
    (ε := ε / 3) (by positivity)
  have ha_ev := (Metric.tendsto_nhds.mp (partialFirstMoment_log_div_n_tendsto_zero hd hk))
    (ε / 3) (by positivity)
  obtain ⟨_, _, _, _, _, _, n_E3, _, hE3⟩ := lemma_E3_planted_partial_profiles hd bk t
    (show (0 : ℝ) < 1 / 2 by norm_num) hk.π_pos hk.π_sum hk.M_nonneg hk.P_eq hk.M_row_sum
    hk.quad_le_one hk.exists_switch
  filter_upwards [ha_ev, Filter.mem_inf_of_left (Filter.eventually_ge_atTop (max (max N₁ n_E3) 4)),
    Filter.mem_inf_of_right (Filter.mem_principal_self {n | AdmissibleN d n})] with n hna hn hadm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdn_pos : (0 : ℝ) < ((d * n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hd (by omega))
  have h2j : 2 * (d * n / 2) = d * n := by rcases hadm.2.2 with ⟨k, hk'⟩; omega
  have hθ : (1 / 2 : ℝ) ≤ (2 * ((d * n / 2 : ℕ) : ℝ)) / ((d * n : ℕ) : ℝ) := by
    rw [show 2 * ((d * n / 2 : ℕ) : ℝ) = ((d * n : ℕ) : ℝ) by exact_mod_cast h2j,
      div_self hdn_pos.ne']
    norm_num
  have ha_pos : 0 < partialFirstMoment d n (d * n / 2) bk t :=
    (hE3 n (d * n / 2) (by omega) (by omega) hθ).1
  have hq_prob : IsProbabilityMeasure (plantedMeasure d n bk t) :=
    isProbabilityMeasure_plantedPartialMeasure hk.π_nonneg hk.M_nonneg ha_pos
  have hb_prob : IsProbabilityMeasure (bernoulliBoolMeasure 0) :=
    isProbabilityMeasure_bernoulliBoolMeasure le_rfl zero_le_one
  have hs0_eq : ∫ x, pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2)
        ∂((plantedMeasure d n bk t).prod (revealMeasure n 0)) =
      ∫ y, Real.log (partialPartitionFn bk y.1 t) ∂plantedMeasure d n bk t := by
    rw [revealMeasure, integral_prod_pi_eq_sum (plantedMeasure d n bk t)
        (fun _ : Fin n => bernoulliBoolMeasure 0)
        (fun x => pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2)),
      integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [smul_eq_mul]; congr 1
    rw [Finset.sum_eq_single (fun _ : Fin n => false)]
    · simp [bernoulliBoolMeasure_real_false zero_le_one, pinnedFreeEnergy, pinnedPartitionFn_false]
    · intro ξ _ hξ
      have hex : ∃ v : Fin n, ξ v = true := by
        by_contra hall; push Not at hall
        exact hξ (funext fun v => Bool.eq_false_iff.mpr (hall v))
      obtain ⟨v₀, hv₀⟩ := hex
      have hprod0 : ∏ v : Fin n, (bernoulliBoolMeasure 0).real {ξ v} = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ v₀)
          (by rw [hv₀, bernoulliBoolMeasure_real_true le_rfl])
      rw [hprod0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hlo : 0 ≤ ((∫ y, Real.log (partialPartitionFn bk y.1 t) ∂plantedMeasure d n bk t) -
      Real.log (partialFirstMoment d n (d * n / 2) bk t)) / (n : ℝ) :=
    div_nonneg (sub_nonneg.mpr (kl_planted_log_partialPartitionFn_ge (by omega) hk ha_pos))
      hn_pos.le
  have hup_fe := hFE0 n (by omega) hadm.2.2
  rw [hs0_eq, hmax0, zero_add] at hup_fe
  have hna_abs : |Real.log (partialFirstMoment d n (d * n / 2) bk t) / (n : ℝ)| < ε / 3 := by
    rwa [Real.dist_eq, sub_zero] at hna
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hlo, sub_div]
  linarith [(abs_lt.mp hna_abs).1]

/-- **`s = 0` corollary of Lemma 4.20** matching `VariationalRSConverse`: under
`SafeBetheKernel bk t` and `UniqueVariationalMaximizer bk d t`,
`n⁻¹ (𝔼_{ℚ_n}[log 𝒵_G] - log a_n) → 0` along `admissibleFilter d`. -/
theorem planted_kl_div_n_tendsto_zero {d : ℕ} (hd : 1 ≤ d)
    {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t)
    (huniq : UniqueVariationalMaximizer bk d t) :
    Tendsto (fun n : ℕ =>
        ((∫ y, Real.log (partialPartitionFn bk y.1 t) ∂plantedMeasure d n bk t) -
          Real.log (partialFirstMoment d n (d * n / 2) bk t)) / (n : ℝ))
      (admissibleFilter d) (𝓝 0) := by
  refine planted_kl_div_n_tendsto_zero_of_variational hd hk fun ν hν => ?_
  let π₀ : Simplex Ω := ⟨fun a => (bk.π (t : ℂ) a).re, hk.π_nonneg, hk.π_sum⟩
  by_cases hdir : ν = diracMessageDist π₀
  · rw [hdir]
    exact (betheFunctional_dirac bk hk.P_real hk.π_pos hk.π_sum (d : ℝ)).le
  rw [betheFunctional_natCast]
  refine (huniq ν hν fun π' hπ' hEq => hdir ?_).le
  have hπeq : π' = π₀ := Subtype.ext hπ'
  exact hπeq ▸ hEq

end Lemma420

/-! ### 2. Lemma 5.6 (`lem:exponential-overlap`) and Model Instantiations -/

section Lemma56

/-- **Lemma 5.6 (`lem:exponential-overlap`, Section 5.2)**: under `SafeBetheKernel bk t` and
`UniqueVariationalMaximizer bk d t`, the planted two-replica empirical overlap concentrates
exponentially around `π(t) ⊗ π(t)`. -/
theorem lemma_5_6_exponential_overlap {d : ℕ} (hd : 1 ≤ d)
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t)
    (huniq : UniqueVariationalMaximizer bk d t) :
    PlantedOverlapExpHyp bk d t := fun η hη =>
  exponential_overlap_of_revealed_entropy hd hk huniq
    (fun s hs0 hs1 ε hε => by
      obtain ⟨N, _, hN⟩ := eventually_planted_pinnedLogLik_div_le hd hk hs0.le hs1.le hε
      exact ⟨N, hN⟩)
    hη

/-- **Lemma 5.6 for the hardcore model (`d ≥ 3`, `α ∈ (0, 1/2)`)**. -/
theorem hardcore_planted_overlap_exp {d : ℕ} (hd : 3 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hαhalf : α < 1 / 2)
    (huniq : UniqueVariationalMaximizer (hardcoreKernel d) d α) :
    PlantedOverlapExpHyp (hardcoreKernel d) d α :=
  lemma_5_6_exponential_overlap (by omega) (safeBetheKernel_hardcore d hα0 hαhalf) huniq

/-- **Lemma 5.6 for the positive-parameter antiferromagnetic Potts model
(`d ≥ 3`, `q ≥ 2`, `β ∈ (0, 1]`)**. -/
theorem potts_planted_overlap_exp {d q : ℕ} (hd : 3 ≤ d) (hq : 2 ≤ q) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (huniq : UniqueVariationalMaximizer (pottsKernel d q) d β) :
    PlantedOverlapExpHyp (pottsKernel d q) d β :=
  lemma_5_6_exponential_overlap (by omega) (safeBetheKernel_potts d hq hβ0 hβ1) huniq

/-- Converts two-replica `PlantedOverlapExpHyp` into the one-replica Nishimori overlap hypothesis
consumed by `VariationalRSConverse.variational_rs_converse_of_entropy_and_overlap`. -/
theorem planted_one_replica_overlap_of_PlantedOverlapExpHyp {d : ℕ} (hd : 1 ≤ d)
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t)
    (hov : PlantedOverlapExpHyp bk d t) :
    ∀ η > 0, ∃ c > 0, ∀ᶠ n in admissibleFilter d,
      (∫ y, (∑ τ : Fin n → Ω,
        if (∃ a b : Ω, η ≤ |empiricalOverlap y.2 τ a b -
            (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) b).re|)
        then partialGibbsProb bk y.1 t τ else 0) ∂plantedMeasure d n bk t) ≤
        Real.exp (-c * (n : ℝ)) := by
  have : Nonempty Ω := hk.nonempty
  intro η hη
  obtain ⟨c, hc, n₀, _, hmain⟩ := hov (η / 2) (half_pos hη)
  obtain ⟨_, _, _, _, _, _, n_E3, _, hE3⟩ := lemma_E3_planted_partial_profiles hd bk t
    (show (0 : ℝ) < 1 / 2 by norm_num) hk.π_pos hk.π_sum hk.M_nonneg hk.P_eq hk.M_row_sum
    hk.quad_le_one hk.exists_switch
  refine ⟨c, hc, ?_⟩
  filter_upwards [Filter.mem_inf_of_left (Filter.eventually_ge_atTop (max (max n₀ n_E3) 1)),
    Filter.mem_inf_of_right (Filter.mem_principal_self {n | AdmissibleN d n})] with n hn hadm
  have hdn_pos : (0 : ℝ) < ((d * n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hd (by omega))
  have h2j : 2 * (d * n / 2) = d * n := by rcases hadm.2.2 with ⟨k, hk'⟩; omega
  have hθ : (1 / 2 : ℝ) ≤ (2 * ((d * n / 2 : ℕ) : ℝ)) / ((d * n : ℕ) : ℝ) := by
    rw [show 2 * ((d * n / 2 : ℕ) : ℝ) = ((d * n : ℕ) : ℝ) by exact_mod_cast h2j,
      div_self hdn_pos.ne']
    norm_num
  have ha_pos : 0 < partialFirstMoment d n (d * n / 2) bk t :=
    (hE3 n (d * n / 2) (by omega) (by omega) hθ).1
  have hq_prob : IsProbabilityMeasure (plantedMeasure d n bk t) :=
    isProbabilityMeasure_plantedPartialMeasure hk.π_nonneg hk.M_nonneg ha_pos
  have hle : (∫ y, (∑ τ : Fin n → Ω,
        if (∃ a b : Ω, η ≤ |empiricalOverlap y.2 τ a b -
            (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) b).re|)
        then partialGibbsProb bk y.1 t τ else 0) ∂plantedMeasure d n bk t) ≤
      ∫ y, (∑ σ : Fin n → Ω, ∑ σ' : Fin n → Ω,
        partialGibbsProb bk y.1 t σ * partialGibbsProb bk y.1 t σ' *
          if ∃ a b : Ω, η / 2 < |empiricalOverlap σ σ' a b -
            (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) b).re| then (1 : ℝ) else 0)
        ∂plantedMeasure d n bk t := by
    rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite,
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun g _ => ?_
    have hZ_pos : 0 < partialPartitionFn bk g t := hk.partialPartitionFn_pos g
    have hμ_nn : ∀ σ : Fin n → Ω, 0 ≤ partialGibbsProb bk g t σ := fun σ => by
      simp only [partialGibbsProb, hZ_pos.ne', ↓reduceIte]
      exact div_nonneg (hk.partialConfigWeight_nonneg g σ) hZ_pos.le
    have hsum_q : ∑ σ : Fin n → Ω, (plantedMeasure d n bk t).real {(g, σ)} =
        (cmPartialMeasure d n (d * n / 2)).real {g} * partialPartitionFn bk g t /
          partialFirstMoment d n (d * n / 2) bk t := by
      simp_rw [plantedMeasure, plantedPartialMeasure_real_singleton hk.π_nonneg hk.M_nonneg ha_pos,
        ← Finset.sum_div, ← Finset.mul_sum]
      rfl
    have hmul_q : ∀ σ : Fin n → Ω, (plantedMeasure d n bk t).real {(g, σ)} =
        ((cmPartialMeasure d n (d * n / 2)).real {g} * partialPartitionFn bk g t /
          partialFirstMoment d n (d * n / 2) bk t) * partialGibbsProb bk g t σ := fun σ => by
      rw [plantedMeasure, plantedPartialMeasure_real_singleton hk.π_nonneg hk.M_nonneg ha_pos]
      simp only [partialGibbsProb, hZ_pos.ne', ↓reduceIte]
      field_simp [hZ_pos.ne', ha_pos.ne']
    simp_rw [smul_eq_mul]
    rw [← Finset.sum_mul, hsum_q]
    simp_rw [hmul_q, mul_assoc, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => ?_)
      (div_nonneg (mul_nonneg measureReal_nonneg hZ_pos.le) ha_pos.le)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun τ _ => ?_
    by_cases h1 : ∃ a b : Ω, η ≤ |empiricalOverlap σ τ a b -
        (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) b).re|
    · have h2 : ∃ a b : Ω, η / 2 < |empiricalOverlap σ τ a b -
          (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) b).re| := by
        obtain ⟨a, b, hab⟩ := h1; exact ⟨a, b, by linarith⟩
      simp [h1, h2]
    · simp only [h1, ↓reduceIte, mul_zero]
      split_ifs
      · exact mul_nonneg (hμ_nn σ) (mul_nonneg (hμ_nn τ) zero_le_one)
      · exact mul_nonneg (hμ_nn σ) (by simp)
  exact hle.trans (hmain n (by omega) hadm.2.2)

end Lemma56

/-! ### 3. Explicit-Rate Two-Replica Overlap Bound -/

section ExplicitRateOverlap

private def revealEventRate {n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (bk : BetheKernel Ω) (t s η' : ℝ) (ξ : Fin n → Bool) (σ σ' : Fin n → Ω) : Prop :=
  ∃ a c : Ω, s * η' * (n : ℝ) / 2 ≤
    |∑ v : Fin n, if ξ v = true then
      ((if σ v = a ∧ σ' v = c then (1 : ℝ) else 0) -
        (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) c).re) else 0|

open Classical in
private lemma overlap_rate_piece1 {n : ℕ} (hn1 : 1 ≤ n) {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {bk : BetheKernel Ω} {t s η' : ℝ} (hk : SafeBetheKernel bk t)
    (hs0 : 0 < s) (hs1 : s < 1) (hη'_pos : 0 < η') (hη'_le1 : η' ≤ 1) (σ σ' : Fin n → Ω)
    (hbad : ∃ a c : Ω, η' < |empiricalOverlap σ σ' a c -
      (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) c).re|) :
    ∑ ξ ∈ Finset.univ.filter (fun ξ : Fin n → Bool => ¬ revealEventRate bk t s η' ξ σ σ'),
      (∏ v : Fin n, if ξ v = true then s else 1 - s) ≤
      2 * Real.exp (-(s * η' ^ 2 / 16) * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  obtain ⟨a, c, hac⟩ := hbad
  let y : Fin n → ℝ := fun v =>
    (if σ v = a ∧ σ' v = c then (1 : ℝ) else 0) - (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) c).re
  have hy_bd : ∀ v, |y v| ≤ 1 := fun v => by
    have hπ1 : 0 ≤ (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) c).re :=
      mul_nonneg (hk.π_nonneg a) (hk.π_nonneg c)
    have hπ2 : (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) c).re ≤ 1 := by
      nlinarith [hk.π_le_one a, hk.π_nonneg c, hk.π_le_one c]
    dsimp only [y]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hsum_y : |∑ v : Fin n, y v| > η' * (n : ℝ) := by
    have heq : ∑ v : Fin n, y v =
        (n : ℝ) * (empiricalOverlap σ σ' a c - (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) c).re) := by
      simp only [y, empiricalOverlap, Fintype.card_fin, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, one_div]
      field_simp [hn_pos.ne']
    rw [heq, abs_mul, abs_of_pos hn_pos, mul_comm]
    exact mul_lt_mul_of_pos_right hac hn_pos
  let X : Fin n → Bool → ℝ := fun v bb => ((if bb = true then (1 : ℝ) else 0) - s) * y v
  have hsub : Finset.univ.filter (fun ξ : Fin n → Bool => ¬ revealEventRate bk t s η' ξ σ σ') ⊆
      Finset.univ.filter (fun ξ : Fin n → Bool => s * η' * (n : ℝ) / 2 ≤ |∑ v, X v (ξ v)|) := by
    intro ξ hξ
    have hlt : |∑ v : Fin n, if ξ v = true then y v else 0| < s * η' * (n : ℝ) / 2 := by
      by_contra hge; push Not at hge; exact (Finset.mem_filter.mp hξ).2 ⟨a, c, hge⟩
    have hXeq : ∑ v : Fin n, X v (ξ v) =
        (∑ v : Fin n, if ξ v = true then y v else 0) - s * ∑ v : Fin n, y v := by
      simp only [X, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun v _ => by cases ξ v <;> simp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [hXeq]
    have htri := abs_sub_abs_le_abs_sub (s * ∑ v, y v) (∑ v, if ξ v = true then y v else 0)
    rw [abs_sub_comm, abs_mul, abs_of_pos hs0] at htri
    have hsy := mul_lt_mul_of_pos_left hsum_y hs0
    linarith
  have hbern := pi_bounded_sum_abs_tail (n := n) (α := Bool)
    (w := fun _ bb => if bb = true then s else 1 - s)
    (fun _ bb => by cases bb <;> simp <;> linarith) (fun _ => by simp) (X := X)
    (fun v bb => by
      rw [abs_mul]
      have h1 : |(if bb = true then (1 : ℝ) else 0) - s| ≤ 1 := by
        cases bb <;> simp only [↓reduceIte, Bool.false_eq_true, zero_sub, abs_neg] <;>
          rw [abs_le] <;> constructor <;> linarith
      nlinarith [hy_bd v, abs_nonneg ((if bb = true then (1 : ℝ) else 0) - s), abs_nonneg (y v)])
    (fun v => by simp [X]; ring) (σsq := s)
    (fun v => by
      have hsq : y v ^ 2 ≤ 1 := by nlinarith [sq_abs (y v), hy_bd v, abs_nonneg (y v)]
      have heq : ∑ bb : Bool, (if bb = true then s else 1 - s) * (X v bb) ^ 2 =
          s * (1 - s) * y v ^ 2 := by simp [X]; ring
      rw [heq]; nlinarith [sq_nonneg (y v), sq_nonneg s])
    (lam := η' / 4) (by positivity) (by linarith) (t := s * η' * (n : ℝ) / 2)
  have hexp_eq : -(η' / 4) * (s * η' * (n : ℝ) / 2) + (n : ℝ) * (η' / 4) ^ 2 * s =
      -(s * η' ^ 2 / 16) * (n : ℝ) := by ring
  rw [hexp_eq] at hbern
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun ξ _ _ =>
    Finset.prod_nonneg fun v _ => by cases ξ v <;> simp <;> linarith).trans hbern

open Classical in
private lemma overlap_rate_piece2 {n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {bk : BetheKernel Ω} {t s η' : ℝ} (hk : SafeBetheKernel bk t)
    (hs0 : 0 < s) (hs1 : s < 1) (hη'_pos : 0 < η') (hη'_le1 : η' ≤ 1) :
    ∑ ξ : Fin n → Bool, (∏ v : Fin n, if ξ v = true then s else 1 - s) *
      ∑ σ : Fin n → Ω, ∑ σ' : Fin n → Ω,
        (∏ v : Fin n, (bk.π (t : ℂ) (σ v)).re) * (∏ v : Fin n, (bk.π (t : ℂ) (σ' v)).re) *
          (if revealEventRate bk t s η' ξ σ σ' then (1 : ℝ) else 0) ≤
      2 * (Fintype.card Ω : ℝ) ^ 2 * Real.exp (-(s * η' ^ 2 / 16) * (n : ℝ)) := by
  let α := Bool × Ω × Ω
  let w3 : Fin n → α → ℝ := fun _ p =>
    (if p.1 = true then s else 1 - s) * (bk.π (t : ℂ) p.2.1).re * (bk.π (t : ℂ) p.2.2).re
  have hw3_nn : ∀ v p, 0 ≤ w3 v p := fun _ p =>
    mul_nonneg (mul_nonneg (by cases p.1 <;> simp <;> linarith) (hk.π_nonneg _)) (hk.π_nonneg _)
  have hw3_sum : ∀ v, ∑ p : α, w3 v p = 1 := fun v => by
    calc ∑ p : α, w3 v p
        = ∑ b : Bool, ∑ a : Ω, ∑ c : Ω,
            ((if b = true then s else 1 - s) * (bk.π (t : ℂ) a).re) * (bk.π (t : ℂ) c).re := by
          simp only [w3, α]; rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      _ = ∑ b : Bool, ∑ a : Ω, (if b = true then s else 1 - s) * (bk.π (t : ℂ) a).re :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
            rw [← Finset.mul_sum, hk.π_sum, mul_one]
      _ = ∑ b : Bool, (if b = true then s else 1 - s) :=
          Finset.sum_congr rfl fun _ _ => by rw [← Finset.mul_sum, hk.π_sum, mul_one]
      _ = 1 := by simp
  let enc : (Fin n → Bool) × (Fin n → Ω) × (Fin n → Ω) ≃ (Fin n → α) :=
    { toFun := fun q v => (q.1 v, q.2.1 v, q.2.2 v)
      invFun := fun y => (fun v => (y v).1, fun v => (y v).2.1, fun v => (y v).2.2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun _ => rfl }
  have hreidx : ∑ ξ : Fin n → Bool, (∏ v : Fin n, if ξ v = true then s else 1 - s) *
      ∑ σ : Fin n → Ω, ∑ σ' : Fin n → Ω,
        (∏ v : Fin n, (bk.π (t : ℂ) (σ v)).re) * (∏ v : Fin n, (bk.π (t : ℂ) (σ' v)).re) *
          (if revealEventRate bk t s η' ξ σ σ' then (1 : ℝ) else 0) =
      ∑ y : Fin n → α, (∏ v : Fin n, w3 v (y v)) *
        (if revealEventRate bk t s η' (fun v => (y v).1) (fun v => (y v).2.1)
            (fun v => (y v).2.2) then (1 : ℝ) else 0) := by
    rw [← Equiv.sum_comp enc]
    simp only [Fintype.sum_prod_type, enc, Equiv.coe_fn_mk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun σ _ =>
      Finset.sum_congr rfl fun σ' _ => ?_
    have hprod : (∏ v : Fin n, w3 v (ξ v, σ v, σ' v)) =
        (∏ v : Fin n, if ξ v = true then s else 1 - s) *
          (∏ v : Fin n, (bk.π (t : ℂ) (σ v)).re) *
          (∏ v : Fin n, (bk.π (t : ℂ) (σ' v)).re) := by
      simp only [w3, Finset.prod_mul_distrib]
    rw [hprod]; ring
  rw [hreidx]
  have hsingle : ∀ a c : Ω,
      ∑ y ∈ Finset.univ.filter (fun y : Fin n → α =>
        s * η' * (n : ℝ) / 2 ≤ |∑ v : Fin n, if (y v).1 = true then
          ((if (y v).2.1 = a ∧ (y v).2.2 = c then (1 : ℝ) else 0) -
            (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) c).re) else 0|),
        ∏ v : Fin n, w3 v (y v) ≤ 2 * Real.exp (-(s * η' ^ 2 / 16) * (n : ℝ)) := fun a c => by
    let X : Fin n → α → ℝ := fun _ p => if p.1 = true then
      (if p.2.1 = a ∧ p.2.2 = c then (1 : ℝ) else 0) -
        (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) c).re else 0
    have hπ1 : 0 ≤ (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) c).re :=
      mul_nonneg (hk.π_nonneg a) (hk.π_nonneg c)
    have hπ2 : (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) c).re ≤ 1 := by
      nlinarith [hk.π_le_one a, hk.π_nonneg c, hk.π_le_one c]
    have hbern := pi_bounded_sum_abs_tail (n := n) (α := α) hw3_nn hw3_sum (X := X)
      (fun _ p => by dsimp only [X]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith)
      (fun _ => by
        simp only [w3, X, α, Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte,
          Bool.false_eq_true, mul_zero, Finset.sum_const_zero, add_zero]
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        have hA : ∑ a' : Ω, ∑ c' : Ω, s * (bk.π (t : ℂ) a').re * (bk.π (t : ℂ) c').re *
            (if a' = a ∧ c' = c then (1 : ℝ) else 0) =
            s * ((bk.π (t : ℂ) a).re * (bk.π (t : ℂ) c).re) := by
          rw [Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single c]
            · simp [mul_assoc]
            · intro c' _ hc'; simp [hc']
            · intro hc; exact absurd (Finset.mem_univ c) hc
          · intro a' _ ha'; exact Finset.sum_eq_zero fun _ _ => by simp [ha']
          · intro ha; exact absurd (Finset.mem_univ a) ha
        have hB : ∑ a' : Ω, ∑ c' : Ω, s * (bk.π (t : ℂ) a').re * (bk.π (t : ℂ) c').re *
            ((bk.π (t : ℂ) a).re * (bk.π (t : ℂ) c).re) =
            s * ((bk.π (t : ℂ) a).re * (bk.π (t : ℂ) c).re) := by
          have h1 : ∑ a' : Ω, ∑ c' : Ω, s * (bk.π (t : ℂ) a').re * (bk.π (t : ℂ) c').re *
              ((bk.π (t : ℂ) a).re * (bk.π (t : ℂ) c).re) =
              (s * ((bk.π (t : ℂ) a).re * (bk.π (t : ℂ) c).re)) *
                ((∑ a' : Ω, (bk.π (t : ℂ) a').re) * ∑ c' : Ω, (bk.π (t : ℂ) c').re) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun c' _ => by ring
          rw [h1, hk.π_sum, mul_one, mul_one]
        rw [hA, hB, sub_self])
      (σsq := s)
      (fun _ => by
        simp only [w3, X, α, Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte,
          Bool.false_eq_true, sq, mul_zero, Finset.sum_const_zero, add_zero]
        calc ∑ a' : Ω, ∑ c' : Ω, s * (bk.π (t : ℂ) a').re * (bk.π (t : ℂ) c').re *
                (((if a' = a ∧ c' = c then (1 : ℝ) else 0) -
                  (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) c).re) *
                ((if a' = a ∧ c' = c then (1 : ℝ) else 0) -
                  (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) c).re))
            ≤ ∑ a' : Ω, ∑ c' : Ω, s * (bk.π (t : ℂ) a').re * (bk.π (t : ℂ) c').re * 1 :=
              Finset.sum_le_sum fun a' _ => Finset.sum_le_sum fun c' _ =>
                mul_le_mul_of_nonneg_left (by split_ifs <;> nlinarith)
                  (mul_nonneg (mul_nonneg hs0.le (hk.π_nonneg _)) (hk.π_nonneg _))
          _ = s := by
              simp_rw [mul_one, ← Finset.mul_sum, hk.π_sum, mul_one,
                ← Finset.mul_sum, hk.π_sum, mul_one])
      (lam := η' / 4) (by positivity) (by linarith) (t := s * η' * (n : ℝ) / 2)
    have hexp_eq : -(η' / 4) * (s * η' * (n : ℝ) / 2) + (n : ℝ) * (η' / 4) ^ 2 * s =
        -(s * η' ^ 2 / 16) * (n : ℝ) := by ring
    rwa [hexp_eq] at hbern
  have hunion : ∀ y : Fin n → α,
      (if revealEventRate bk t s η' (fun v => (y v).1) (fun v => (y v).2.1)
          (fun v => (y v).2.2) then (1 : ℝ) else 0) ≤
      ∑ a : Ω, ∑ c : Ω, if s * η' * (n : ℝ) / 2 ≤
        |∑ v : Fin n, if (y v).1 = true then
          ((if (y v).2.1 = a ∧ (y v).2.2 = c then (1 : ℝ) else 0) -
            (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) c).re) else 0| then (1 : ℝ) else 0 := fun y => by
    let ind : Ω → Ω → ℝ := fun a c =>
      if s * η' * (n : ℝ) / 2 ≤
        |∑ v : Fin n, if (y v).1 = true then
          ((if (y v).2.1 = a ∧ (y v).2.2 = c then (1 : ℝ) else 0) -
            (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) c).re) else 0| then 1 else 0
    have hind_nn : ∀ a c : Ω, 0 ≤ ind a c := fun a c => by
      dsimp only [ind]; split_ifs <;> positivity
    change _ ≤ ∑ a : Ω, ∑ c : Ω, ind a c
    by_cases hH : revealEventRate bk t s η' (fun v => (y v).1) (fun v => (y v).2.1)
        (fun v => (y v).2.2)
    · simp only [hH, ↓reduceIte]
      obtain ⟨a, c, hac⟩ := hH
      have h1 : (1 : ℝ) = ind a c := by simp [ind, hac]
      rw [h1]
      exact (Finset.single_le_sum (fun c' _ => hind_nn a c') (Finset.mem_univ c)).trans
        (Finset.single_le_sum (fun a' _ => Finset.sum_nonneg fun c' _ => hind_nn a' c')
          (Finset.mem_univ a))
    · simp only [hH, ↓reduceIte]
      exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun c _ => hind_nn a c
  calc ∑ y : Fin n → α, (∏ v : Fin n, w3 v (y v)) *
          (if revealEventRate bk t s η' (fun v => (y v).1) (fun v => (y v).2.1)
              (fun v => (y v).2.2) then (1 : ℝ) else 0)
      ≤ ∑ a : Ω, ∑ c : Ω, ∑ y ∈ Finset.univ.filter (fun y : Fin n → α =>
          s * η' * (n : ℝ) / 2 ≤ |∑ v : Fin n, if (y v).1 = true then
            ((if (y v).2.1 = a ∧ (y v).2.2 = c then (1 : ℝ) else 0) -
              (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) c).re) else 0|),
          ∏ v : Fin n, w3 v (y v) := by
        refine (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hunion y)
          (Finset.prod_nonneg fun v _ => hw3_nn v (y v))).trans ?_
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun c _ => ?_
        rw [Finset.sum_filter]
        exact Finset.sum_le_sum fun y _ => by split_ifs <;> simp
    _ ≤ ∑ _a : Ω, ∑ _c : Ω, 2 * Real.exp (-(s * η' ^ 2 / 16) * (n : ℝ)) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => hsingle a c
    _ = 2 * (Fintype.card Ω : ℝ) ^ 2 * Real.exp (-(s * η' ^ 2 / 16) * (n : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

open Classical in
private lemma overlap_rate_piece3 {d n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {bk : BetheKernel Ω} {t s η' b : ℝ} (hk : SafeBetheKernel bk t)
    (g : RegPairing d n) (ξ : Fin n → Bool) :
    ∑ σ : Fin n → Ω, ∑ σ' : Fin n → Ω,
      partialGibbsProb bk g t σ * partialGibbsProb bk g t σ' *
        (if revealEventRate bk t s η' ξ σ σ' ∧
            pinnedLogLik bk t (g, σ, ξ) + pinnedLogLik bk t (g, σ', ξ) ≤
              b * (n : ℝ) / 2 then (1 : ℝ) else 0) ≤
    Real.exp (b * (n : ℝ) / 2) * ∑ σ : Fin n → Ω, ∑ σ' : Fin n → Ω,
      (∏ v : Fin n, (bk.π (t : ℂ) (σ v)).re) * (∏ v : Fin n, (bk.π (t : ℂ) (σ' v)).re) *
        (if revealEventRate bk t s η' ξ σ σ' then (1 : ℝ) else 0) := by
  have hZ_pos : 0 < partialPartitionFn bk g t := hk.partialPartitionFn_pos g
  have hμ_nn : ∀ σ : Fin n → Ω, 0 ≤ partialGibbsProb bk g t σ := fun σ => by
    simp only [partialGibbsProb, hZ_pos.ne', ↓reduceIte]
    exact div_nonneg (hk.partialConfigWeight_nonneg g σ) hZ_pos.le
  let Valid : Finset (Fin n → Option Ω) :=
    Finset.univ.filter fun m => ∀ v : Fin n, (m v).isSome ↔ ξ v = true
  have hmask_valid : ∀ σ, revealMask ξ σ ∈ Valid := fun σ =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v => by cases h : ξ v <;> simp [revealMask, h]⟩
  let Hm (m m' : Fin n → Option Ω) : Prop :=
    ∃ a c : Ω, s * η' * (n : ℝ) / 2 ≤
      |∑ v : Fin n, (match m v, m' v with
        | some x, some y =>
          (if x = a ∧ y = c then (1 : ℝ) else 0) - (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) c).re
        | _, _ => 0)|
  have hH_mask : ∀ σ σ',
      revealEventRate bk t s η' ξ σ σ' ↔ Hm (revealMask ξ σ) (revealMask ξ σ') := fun σ σ' => by
    simp only [revealEventRate, Hm, revealMask]
    refine exists_congr fun a => exists_congr fun c => ?_
    have heq : ∀ v : Fin n,
        (if ξ v = true then ((if σ v = a ∧ σ' v = c then (1 : ℝ) else 0) -
          (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) c).re) else 0) =
        match (if ξ v = true then some (σ v) else none),
              (if ξ v = true then some (σ' v) else none) with
        | some x, some y =>
          (if x = a ∧ y = c then (1 : ℝ) else 0) - (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) c).re
        | _, _ => 0 := fun v => by cases ξ v <;> simp
    simp_rw [heq]
  have hmask_prior_eq : ∀ m ∈ Valid,
      ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Ω => revealMask ξ σ = m),
        (∏ v : Fin n, (bk.π (t : ℂ) (σ v)).re) = maskPrior bk t m := fun m hm => by
    have hprod := Fintype.prod_sum (fun (v : Fin n) (a : Ω) =>
      if (if ξ v = true then some a else none) = m v then (bk.π (t : ℂ) a).re else 0)
    have hlhs : (∏ v : Fin n, ∑ a : Ω,
        if (if ξ v = true then some a else none) = m v then (bk.π (t : ℂ) a).re else 0) =
        maskPrior bk t m := Finset.prod_congr rfl fun v _ => by
      by_cases hξ : ξ v = true
      · have his : (m v).isSome = true := ((Finset.mem_filter.mp hm).2 v).mpr hξ
        cases hmv : m v with
        | none => simp [hmv] at his
        | some b => simp [hξ]
      · have hnone : m v = none := Option.not_isSome_iff_eq_none.mp fun hs =>
          hξ (((Finset.mem_filter.mp hm).2 v).mp hs)
        simpa [hξ, hnone] using hk.π_sum
    rw [hlhs] at hprod; rw [hprod, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hmeq : revealMask ξ σ = m
    · simp only [hmeq, ↓reduceIte]
      exact Finset.prod_congr rfl fun v _ => by
        have hv := congrFun hmeq v; simp [revealMask] at hv; simp [hv]
    · simp only [hmeq, ↓reduceIte]
      have hex : ∃ v, (if ξ v = true then some (σ v) else none) ≠ m v := by
        by_contra hall; push Not at hall; exact hmeq (funext hall)
      obtain ⟨v₀, hv₀⟩ := hex
      exact (Finset.prod_eq_zero (Finset.mem_univ v₀) (by simp [hv₀])).symm
  have hll_mask : ∀ (σ : Fin n → Ω), 0 < maskProb bk g t ξ (revealMask ξ σ) →
      pinnedLogLik bk t (g, σ, ξ) =
        Real.log (maskProb bk g t ξ (revealMask ξ σ)) -
          Real.log (maskPrior bk t (revealMask ξ σ)) := fun σ hm_pos => by
    have hfilt_eq : Finset.univ.filter (fun ς : Fin n → Ω => ∀ v, ξ v = true → ς v = σ v) =
        Finset.univ.filter (fun ς : Fin n → Ω => revealMask ξ ς = revealMask ξ σ) := by
      ext ς; simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, revealMask]
      exact ⟨fun h v => by by_cases hv : ξ v = true <;> simp [hv, h v],
        fun h v hv => by simpa [hv] using h v⟩
    have hpin_eq : pinnedPartitionFn bk g t σ ξ / partialPartitionFn bk g t =
        maskProb bk g t ξ (revealMask ξ σ) := by
      unfold pinnedPartitionFn maskProb
      rw [hfilt_eq, Finset.sum_div]
      exact Finset.sum_congr rfl fun ς _ => by simp [partialGibbsProb, hZ_pos.ne']
    have hpin_pos : 0 < pinnedPartitionFn bk g t σ ξ := by
      rw [(div_eq_iff hZ_pos.ne').mp hpin_eq]; exact mul_pos hm_pos hZ_pos
    have hlog_prior : Real.log (maskPrior bk t (revealMask ξ σ)) =
        ∑ v ∈ Finset.univ.filter (fun v : Fin n => ξ v = true),
          Real.log ((bk.π (t : ℂ) (σ v)).re) := by
      rw [maskPrior, Real.log_prod fun v _ => by
          cases h : ξ v <;> simp [revealMask, h, (hk.π_pos _).ne'], Finset.sum_filter]
      exact Finset.sum_congr rfl fun v _ => by cases h : ξ v <;> simp [revealMask, h]
    unfold pinnedLogLik pinnedFreeEnergy
    rw [← hpin_eq, Real.log_div hpin_pos.ne' hZ_pos.ne', hlog_prior]; ring
  have hmp_pos : ∀ mm : Fin n → Option Ω, 0 < maskPrior bk t mm := fun mm =>
    Finset.prod_pos fun v _ => by
      cases mm v with
      | none => exact zero_lt_one
      | some a => exact hk.π_pos a
  rw [← Finset.sum_fiberwise_of_maps_to (g := revealMask ξ) (t := Valid)
      (fun σ _ => hmask_valid σ),
    ← Finset.sum_fiberwise_of_maps_to (g := revealMask ξ) (t := Valid)
      (fun σ _ => hmask_valid σ), Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  rw [Finset.sum_comm, ← Finset.sum_fiberwise_of_maps_to (g := revealMask ξ) (t := Valid)
      (fun σ' _ => hmask_valid σ'),
    Finset.sum_comm, ← Finset.sum_fiberwise_of_maps_to (g := revealMask ξ) (t := Valid)
      (fun σ' _ => hmask_valid σ'), Finset.mul_sum]
  refine Finset.sum_le_sum fun m' hm' => ?_
  by_cases hH : Hm m m'
  · have hrhs : Real.exp (b * (n : ℝ) / 2) *
        ∑ σ' ∈ Finset.univ.filter (fun σ' : Fin n → Ω => revealMask ξ σ' = m'),
        ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Ω => revealMask ξ σ = m),
          (∏ v : Fin n, (bk.π (t : ℂ) (σ v)).re) * (∏ v : Fin n, (bk.π (t : ℂ) (σ' v)).re) *
            (if revealEventRate bk t s η' ξ σ σ' then (1 : ℝ) else 0) =
        Real.exp (b * (n : ℝ) / 2) * (maskPrior bk t m * maskPrior bk t m') := by
      congr 1
      have h1 : ∑ σ' ∈ Finset.univ.filter (fun σ' : Fin n → Ω => revealMask ξ σ' = m'),
          ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Ω => revealMask ξ σ = m),
            (∏ v : Fin n, (bk.π (t : ℂ) (σ v)).re) * (∏ v : Fin n, (bk.π (t : ℂ) (σ' v)).re) *
              (if revealEventRate bk t s η' ξ σ σ' then (1 : ℝ) else 0) =
          ∑ σ' ∈ Finset.univ.filter (fun σ' : Fin n → Ω => revealMask ξ σ' = m'),
          ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Ω => revealMask ξ σ = m),
            (∏ v : Fin n, (bk.π (t : ℂ) (σ v)).re) * (∏ v : Fin n, (bk.π (t : ℂ) (σ' v)).re) :=
        Finset.sum_congr rfl fun σ' hσ' => Finset.sum_congr rfl fun σ hσ => by
          have : revealEventRate bk t s η' ξ σ σ' := (hH_mask σ σ').mpr
            (by rw [(Finset.mem_filter.mp hσ).2, (Finset.mem_filter.mp hσ').2]; exact hH)
          simp [this]
      rw [h1]; simp_rw [← Finset.sum_mul, hmask_prior_eq m hm, ← Finset.mul_sum,
        hmask_prior_eq m' hm']
    rw [hrhs]
    by_cases hpos : 0 < maskProb bk g t ξ m ∧ 0 < maskProb bk g t ξ m'
    · by_cases hlog : (Real.log (maskProb bk g t ξ m) - Real.log (maskPrior bk t m)) +
          (Real.log (maskProb bk g t ξ m') - Real.log (maskPrior bk t m')) ≤ b * (n : ℝ) / 2
      · have hpr_pos := mul_pos (hmp_pos m) (hmp_pos m')
        have hle_exp : maskProb bk g t ξ m * maskProb bk g t ξ m' ≤
            Real.exp (b * (n : ℝ) / 2) * (maskPrior bk t m * maskPrior bk t m') := by
          have h1 : Real.log (maskProb bk g t ξ m * maskProb bk g t ξ m' /
              (maskPrior bk t m * maskPrior bk t m')) ≤ b * (n : ℝ) / 2 := by
            rw [Real.log_div (mul_pos hpos.1 hpos.2).ne' hpr_pos.ne',
              Real.log_mul hpos.1.ne' hpos.2.ne',
              Real.log_mul (hmp_pos m).ne' (hmp_pos m').ne']
            linarith
          have h2 := Real.exp_le_exp.mpr h1
          rwa [Real.exp_log (div_pos (mul_pos hpos.1 hpos.2) hpr_pos), div_le_iff₀ hpr_pos] at h2
        calc _ ≤ ∑ σ' ∈ Finset.univ.filter (fun σ' : Fin n → Ω => revealMask ξ σ' = m'),
              ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Ω => revealMask ξ σ = m),
                partialGibbsProb bk g t σ * partialGibbsProb bk g t σ' :=
              Finset.sum_le_sum fun σ' _ => Finset.sum_le_sum fun σ _ => by
                split_ifs <;> nlinarith [mul_nonneg (hμ_nn σ) (hμ_nn σ')]
          _ = maskProb bk g t ξ m * maskProb bk g t ξ m' := by
              simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; rfl
          _ ≤ _ := hle_exp
      · rw [Finset.sum_eq_zero fun σ' hσ' => Finset.sum_eq_zero fun σ hσ => by
          have hmσ := (Finset.mem_filter.mp hσ).2
          have hmσ' := (Finset.mem_filter.mp hσ').2
          have hll1 := hll_mask σ (hmσ.symm ▸ hpos.1); rw [hmσ] at hll1
          have hll2 := hll_mask σ' (hmσ'.symm ▸ hpos.2); rw [hmσ'] at hll2
          have hnot : ¬ (revealEventRate bk t s η' ξ σ σ' ∧ pinnedLogLik bk t (g, σ, ξ) +
              pinnedLogLik bk t (g, σ', ξ) ≤ b * (n : ℝ) / 2) := fun ⟨_, hle'⟩ =>
            hlog (by linarith)
          simp [hnot]]
        exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (hmp_pos m).le (hmp_pos m').le)
    · rw [show (∑ σ' ∈ Finset.univ.filter (fun σ' : Fin n → Ω => revealMask ξ σ' = m'),
          ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Ω => revealMask ξ σ = m),
            partialGibbsProb bk g t σ * partialGibbsProb bk g t σ' *
              (if revealEventRate bk t s η' ξ σ σ' ∧
                  pinnedLogLik bk t (g, σ, ξ) + pinnedLogLik bk t (g, σ', ξ) ≤
                  b * (n : ℝ) / 2 then (1 : ℝ) else 0)) = 0 from by
        rcases not_and_or.mp hpos with h1 | h2
        · have hm0 : maskProb bk g t ξ m = 0 :=
            le_antisymm (not_lt.mp h1) (Finset.sum_nonneg fun σ _ => hμ_nn σ)
          refine Finset.sum_eq_zero fun σ' _ => Finset.sum_eq_zero fun σ hσ => ?_
          simp [(Finset.sum_eq_zero_iff_of_nonneg fun τ _ => hμ_nn τ).mp hm0 σ hσ]
        · have hm0 : maskProb bk g t ξ m' = 0 :=
            le_antisymm (not_lt.mp h2) (Finset.sum_nonneg fun σ _ => hμ_nn σ)
          refine Finset.sum_eq_zero fun σ' hσ' => Finset.sum_eq_zero fun σ _ => ?_
          simp [(Finset.sum_eq_zero_iff_of_nonneg fun τ _ => hμ_nn τ).mp hm0 σ' hσ']]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (hmp_pos m).le (hmp_pos m').le)
  · rw [Finset.sum_eq_zero fun σ' hσ' => Finset.sum_eq_zero fun σ hσ => by
      have hnotH : ¬ revealEventRate bk t s η' ξ σ σ' := by
        rw [hH_mask, (Finset.mem_filter.mp hσ).2, (Finset.mem_filter.mp hσ').2]; exact hH
      simp [hnotH]]
    exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => hk.π_nonneg _)
        (Finset.prod_nonneg fun _ _ => hk.π_nonneg _)) (by split_ifs <;> positivity))

/-- Explicit-rate two-replica exponential overlap bound from a fixed reveal fraction `s ∈ (0, 1)`,
variational bound `maxRevealedBethe ≤ b / 16`, Lemma 4.20 expectation bound, and an explicit
`exp(-c₀ n)` upper tail for `ℓ_s`. -/
theorem overlap_exp_bound_of_params {d : ℕ} (hd : 1 ≤ d)
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {bk : BetheKernel Ω} {t s η c₀ : ℝ} (hk : SafeBetheKernel bk t)
    (hs0 : 0 < s) (hs1 : s < 1) (hη : 0 < η) (hc₀ : 0 < c₀)
    (hmax : maxRevealedBethe bk d t s ≤ (s * (min η 1) ^ 2 / 16) / 16)
    (h420 : ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n → Even (d * n) →
      let P := plantedRevealProd d n bk t s
      (1 / (n : ℝ)) * ∫ x, pinnedLogLik bk t (x.1.1, x.1.2, x.2) ∂P ≤
        maxRevealedBethe bk d t s + (s * (min η 1) ^ 2 / 16) / 16)
    (htail : ∃ N₂ : ℕ, ∀ n : ℕ, N₂ ≤ n → Even (d * n) →
      let P := plantedRevealProd d n bk t s
      P.real {x | ((s * (min η 1) ^ 2 / 16) / 8) * (n : ℝ) <
          pinnedLogLik bk t (x.1.1, x.1.2, x.2) -
            ∫ z, pinnedLogLik bk t (z.1.1, z.1.2, z.2) ∂P} ≤
        Real.exp (-c₀ * (n : ℝ))) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ n : ℕ, n₀ ≤ n → Even (d * n) →
        ∫ y, (∑ σ : Fin n → Ω, ∑ σ' : Fin n → Ω,
          partialGibbsProb bk y.1 t σ * partialGibbsProb bk y.1 t σ' *
            if ∃ a b : Ω, η < |empiricalOverlap σ σ' a b -
              (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) b).re| then (1 : ℝ) else 0)
          ∂plantedMeasure d n bk t ≤
        Real.exp (-(min ((s * (min η 1) ^ 2 / 16) / 2) c₀ / 2) * (n : ℝ)) := by
  classical
  have : Nonempty Ω := hk.nonempty
  let η' : ℝ := min η 1
  have hη'_pos : 0 < η' := lt_min hη zero_lt_one
  have hη'_le1 : η' ≤ 1 := min_le_right η 1
  have hη'_leη : η' ≤ η := min_le_left η 1
  let b : ℝ := s * η' ^ 2 / 16
  have hb_pos : 0 < b := by positivity
  obtain ⟨N₁, hN₁⟩ := h420
  obtain ⟨N₂, hN₂⟩ := htail
  obtain ⟨_, _, _, _, _, _, N₃, _, hE3⟩ := lemma_E3_planted_partial_profiles hd bk t
    (show (0 : ℝ) < 1 / 2 by norm_num) hk.π_pos hk.π_sum hk.M_nonneg hk.P_eq hk.M_row_sum
    hk.quad_le_one hk.exists_switch
  let r₀ : ℝ := min (b / 2) c₀
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) hc₀
  let Ctot : ℝ := 4 + 2 * (Fintype.card Ω : ℝ) ^ 2
  have hCtot_ge1 : 1 ≤ Ctot := by
    have : (0 : ℝ) ≤ (Fintype.card Ω : ℝ) ^ 2 := sq_nonneg _
    dsimp only [Ctot]; linarith
  let N₄ : ℕ := Nat.ceil (2 * Real.log Ctot / r₀) + 1
  refine ⟨max N₁ (max N₂ (max N₃ (max N₄ 1))), by omega, fun n hn heven => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hdn_pos : (0 : ℝ) < ((d * n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hd hn1)
  have h2j : 2 * (d * n / 2) = d * n := by rcases heven with ⟨k, hk'⟩; omega
  have hθ : (1 / 2 : ℝ) ≤ (2 * ((d * n / 2 : ℕ) : ℝ)) / ((d * n : ℕ) : ℝ) := by
    rw [show 2 * ((d * n / 2 : ℕ) : ℝ) = ((d * n : ℕ) : ℝ) by exact_mod_cast h2j,
      div_self hdn_pos.ne']
    norm_num
  have ha_pos : 0 < partialFirstMoment d n (d * n / 2) bk t :=
    (hE3 n (d * n / 2) (by omega) (by omega) hθ).1
  have hcm_prob : IsProbabilityMeasure (cmPartialMeasure d n (d * n / 2)) :=
    isProbabilityMeasure_cmPartialMeasure (by omega)
  have hq_prob : IsProbabilityMeasure (plantedMeasure d n bk t) :=
    isProbabilityMeasure_plantedPartialMeasure hk.π_nonneg hk.M_nonneg ha_pos
  have hb_prob : IsProbabilityMeasure (bernoulliBoolMeasure s) :=
    isProbabilityMeasure_bernoulliBoolMeasure hs0.le hs1.le
  have hr_prob : IsProbabilityMeasure (revealMeasure n s) :=
    isProbabilityMeasure_revealMeasure n hs0.le hs1.le
  let P := plantedRevealProd d n bk t s
  have hP_prob : IsProbabilityMeasure P :=
    isProbabilityMeasure_plantedRevealProd hk ha_pos hs0.le hs1.le
  have hmean_le : ∫ x, pinnedLogLik bk t (x.1.1, x.1.2, x.2) ∂P ≤ b / 8 * (n : ℝ) := by
    have h1 := hN₁ n (by omega) heven
    dsimp only at h1
    have h2 : (1 / (n : ℝ)) * ∫ x, pinnedLogLik bk t (x.1.1, x.1.2, x.2) ∂P ≤ b / 8 := by
      dsimp only [b, η', P]; linarith
    rw [one_div, inv_mul_le_iff₀ hn_pos] at h2
    linarith
  have hll_tail : P.real {x | b * (n : ℝ) / 4 < pinnedLogLik bk t (x.1.1, x.1.2, x.2)} ≤
      Real.exp (-c₀ * (n : ℝ)) := by
    have hsub : {x : (RegPairing d n × (Fin n → Ω)) × (Fin n → Bool) |
          b * (n : ℝ) / 4 < pinnedLogLik bk t (x.1.1, x.1.2, x.2)} ⊆
        {x | (b / 8) * (n : ℝ) < pinnedLogLik bk t (x.1.1, x.1.2, x.2) -
          ∫ z, pinnedLogLik bk t (z.1.1, z.1.2, z.2) ∂P} := fun x hx => by
      change b * (n : ℝ) / 4 < pinnedLogLik bk t (x.1.1, x.1.2, x.2) at hx
      change (b / 8) * (n : ℝ) < pinnedLogLik bk t (x.1.1, x.1.2, x.2) -
        ∫ z, pinnedLogLik bk t (z.1.1, z.1.2, z.2) ∂P
      linarith
    exact (measureReal_mono hsub).trans (hN₂ n (by omega) heven)
  let wG (g : RegPairing d n) : ℝ :=
    (cmPartialMeasure d n (d * n / 2)).real {g} * partialPartitionFn bk g t /
      partialFirstMoment d n (d * n / 2) bk t
  have hwG_nn : ∀ g, 0 ≤ wG g := fun g =>
    div_nonneg (mul_nonneg measureReal_nonneg (hk.partialPartitionFn_pos g).le) ha_pos.le
  have hwG_sum : ∑ g : RegPairing d n, wG g = 1 := by
    simp only [wG, ← Finset.sum_div]
    have hint : (∑ g : RegPairing d n, (cmPartialMeasure d n (d * n / 2)).real {g} *
        partialPartitionFn bk g t) = partialFirstMoment d n (d * n / 2) bk t := by
      rw [partialFirstMoment, integral_fintype Integrable.of_finite]; rfl
    rw [hint, div_self ha_pos.ne']
  let wξ (ξ : Fin n → Bool) : ℝ := ∏ v : Fin n, if ξ v = true then s else 1 - s
  have hwξ_nn : ∀ ξ, 0 ≤ wξ ξ := fun ξ => Finset.prod_nonneg fun v _ => by
    cases ξ v <;> simp <;> linarith
  have hwξ_sum : ∑ ξ : Fin n → Bool, wξ ξ = 1 := by
    have hprod := Fintype.prod_sum (fun (_ : Fin n) (bb : Bool) => if bb = true then s else 1 - s)
    have h1 : (∏ _v : Fin n, ∑ bb : Bool, if bb = true then s else 1 - s) = 1 := by simp
    rw [h1] at hprod; exact hprod.symm
  have hμ_sum : ∀ g : RegPairing d n, ∑ σ : Fin n → Ω, partialGibbsProb bk g t σ = 1 := fun g => by
    have hZne := (hk.partialPartitionFn_pos g).ne'
    simp only [partialGibbsProb, hZne, ↓reduceIte, ← Finset.sum_div]
    exact div_self hZne
  have hμ_nn : ∀ (g : RegPairing d n) (σ : Fin n → Ω),
      0 ≤ partialGibbsProb bk g t σ := fun g σ => by
    have hZpos := hk.partialPartitionFn_pos g
    simp only [partialGibbsProb, hZpos.ne', ↓reduceIte]
    exact div_nonneg (hk.partialConfigWeight_nonneg g σ) hZpos.le
  let Bad (σ σ' : Fin n → Ω) : Prop :=
    ∃ a c : Ω, η' < |empiricalOverlap σ σ' a c - (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) c).re|
  let H := revealEventRate (n := n) bk t s η'
  have hpiece1 : ∀ σ σ' : Fin n → Ω, Bad σ σ' →
      ∑ ξ ∈ Finset.univ.filter (fun ξ : Fin n → Bool => ¬ H ξ σ σ'), wξ ξ ≤
        2 * Real.exp (-b * (n : ℝ)) := fun σ σ' hbad =>
    overlap_rate_piece1 hn1 hk hs0 hs1 hη'_pos hη'_le1 σ σ' hbad
  have hpiece2 : ∑ ξ : Fin n → Bool, wξ ξ * ∑ σ : Fin n → Ω, ∑ σ' : Fin n → Ω,
        (∏ v : Fin n, (bk.π (t : ℂ) (σ v)).re) * (∏ v : Fin n, (bk.π (t : ℂ) (σ' v)).re) *
          (if H ξ σ σ' then (1 : ℝ) else 0) ≤
      2 * (Fintype.card Ω : ℝ) ^ 2 * Real.exp (-b * (n : ℝ)) :=
    overlap_rate_piece2 hk hs0 hs1 hη'_pos hη'_le1
  have hpiece3 : ∀ (g : RegPairing d n) (ξ : Fin n → Bool),
      ∑ σ : Fin n → Ω, ∑ σ' : Fin n → Ω,
        partialGibbsProb bk g t σ * partialGibbsProb bk g t σ' *
          (if H ξ σ σ' ∧ pinnedLogLik bk t (g, σ, ξ) + pinnedLogLik bk t (g, σ', ξ) ≤
              b * (n : ℝ) / 2 then (1 : ℝ) else 0) ≤
      Real.exp (b * (n : ℝ) / 2) * ∑ σ : Fin n → Ω, ∑ σ' : Fin n → Ω,
        (∏ v : Fin n, (bk.π (t : ℂ) (σ v)).re) * (∏ v : Fin n, (bk.π (t : ℂ) (σ' v)).re) *
          (if H ξ σ σ' then (1 : ℝ) else 0) := fun g ξ =>
    overlap_rate_piece3 hk g ξ
  have hlhs_eq : ∫ y, (∑ σ : Fin n → Ω, ∑ σ' : Fin n → Ω,
      partialGibbsProb bk y.1 t σ * partialGibbsProb bk y.1 t σ' *
        if ∃ a c : Ω, η < |empiricalOverlap σ σ' a c -
          (bk.π (t : ℂ) a).re * (bk.π (t : ℂ) c).re| then (1 : ℝ) else 0)
      ∂plantedMeasure d n bk t ≤
      ∑ g : RegPairing d n, wG g * ∑ ξ : Fin n → Bool, wξ ξ *
        ∑ σ : Fin n → Ω, ∑ σ' : Fin n → Ω,
          partialGibbsProb bk g t σ * partialGibbsProb bk g t σ' *
            (if Bad σ σ' then (1 : ℝ) else 0) := by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun g _ => ?_
    simp_rw [smul_eq_mul, ← Finset.sum_mul, plantedMeasure,
      plantedPartialMeasure_real_singleton hk.π_nonneg hk.M_nonneg ha_pos,
      ← Finset.sum_div, ← Finset.mul_sum]
    change wG g * _ ≤ _
    rw [hwξ_sum, one_mul]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun σ' _ =>
      mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hμ_nn g σ) (hμ_nn g σ'))) (hwG_nn g)
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2; obtain ⟨a, c, hac⟩ := h1; exact ⟨a, c, lt_of_le_of_lt hη'_leη hac⟩
    · exact zero_le_one
    · exact le_rfl
  have hdecomp_pt : ∀ (g : RegPairing d n) (ξ : Fin n → Bool) (σ σ' : Fin n → Ω),
      (if Bad σ σ' then (1 : ℝ) else 0) ≤
      (if Bad σ σ' ∧ ¬ H ξ σ σ' then (1 : ℝ) else 0) +
      (if H ξ σ σ' ∧ pinnedLogLik bk t (g, σ, ξ) + pinnedLogLik bk t (g, σ', ξ) ≤
          b * (n : ℝ) / 2 then (1 : ℝ) else 0) +
      (if b * (n : ℝ) / 4 < pinnedLogLik bk t (g, σ, ξ) then (1 : ℝ) else 0) +
      (if b * (n : ℝ) / 4 < pinnedLogLik bk t (g, σ', ξ) then (1 : ℝ) else 0) := by
    intro g ξ σ σ'
    by_cases hB : Bad σ σ'
    · by_cases hH : H ξ σ σ'
      · by_cases hL : pinnedLogLik bk t (g, σ, ξ) + pinnedLogLik bk t (g, σ', ξ) ≤ b * (n : ℝ) / 2
        · simp [hB, hH, hL]; split_ifs <;> norm_num
        · push Not at hL
          by_cases h1 : b * (n : ℝ) / 4 < pinnedLogLik bk t (g, σ, ξ)
          · simp [hB, hH, h1, not_le.mpr hL]; split_ifs <;> norm_num
          · have h2 : b * (n : ℝ) / 4 < pinnedLogLik bk t (g, σ', ξ) := by linarith
            simp [hB, hH, h1, h2, not_le.mpr hL]
      · simp [hB, hH]; split_ifs <;> norm_num
    · simp only [hB, ↓reduceIte, false_and]; split_ifs <;> norm_num
  have hll_sum : ∑ g : RegPairing d n, wG g * ∑ ξ : Fin n → Bool, wξ ξ *
      ∑ σ : Fin n → Ω, ∑ σ' : Fin n → Ω,
        partialGibbsProb bk g t σ * partialGibbsProb bk g t σ' *
          (if b * (n : ℝ) / 4 < pinnedLogLik bk t (g, σ, ξ) then (1 : ℝ) else 0) =
      P.real {x | b * (n : ℝ) / 4 < pinnedLogLik bk t (x.1.1, x.1.2, x.2)} := by
    have h1 : ∀ g ξ, ∑ σ : Fin n → Ω, ∑ σ' : Fin n → Ω,
        partialGibbsProb bk g t σ * partialGibbsProb bk g t σ' *
          (if b * (n : ℝ) / 4 < pinnedLogLik bk t (g, σ, ξ) then (1 : ℝ) else 0) =
        ∑ σ : Fin n → Ω, partialGibbsProb bk g t σ *
          (if b * (n : ℝ) / 4 < pinnedLogLik bk t (g, σ, ξ) then (1 : ℝ) else 0) := fun g ξ =>
      Finset.sum_congr rfl fun σ _ => by
        rw [show (∑ σ' : Fin n → Ω, partialGibbsProb bk g t σ * partialGibbsProb bk g t σ' *
              (if b * (n : ℝ) / 4 < pinnedLogLik bk t (g, σ, ξ) then (1 : ℝ) else 0)) =
            (∑ σ' : Fin n → Ω, partialGibbsProb bk g t σ') * (partialGibbsProb bk g t σ *
              (if b * (n : ℝ) / 4 < pinnedLogLik bk t (g, σ, ξ) then (1 : ℝ) else 0)) by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring, hμ_sum g, one_mul]
    simp_rw [h1]
    have hint_ind : P.real {x | b * (n : ℝ) / 4 < pinnedLogLik bk t (x.1.1, x.1.2, x.2)} =
        ∫ x, (if b * (n : ℝ) / 4 < pinnedLogLik bk t (x.1.1, x.1.2, x.2) then
          (1 : ℝ) else 0) ∂P := by
      have hite : (fun x : (RegPairing d n × (Fin n → Ω)) × (Fin n → Bool) =>
            if b * (n : ℝ) / 4 < pinnedLogLik bk t (x.1.1, x.1.2, x.2) then (1 : ℝ) else 0) =
          {x | b * (n : ℝ) / 4 < pinnedLogLik bk t (x.1.1, x.1.2, x.2)}.indicator (fun _ => 1) := by
        ext x; by_cases h : b * (n : ℝ) / 4 < pinnedLogLik bk t (x.1.1, x.1.2, x.2) <;> simp [h]
      rw [hite, integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_one]
    rw [hint_ind, show P = (plantedMeasure d n bk t).prod (revealMeasure n s) from rfl,
      revealMeasure, integral_prod_pi_eq_sum (plantedMeasure d n bk t)
        (fun _ : Fin n => bernoulliBoolMeasure s)
        (fun x => if b * (n : ℝ) / 4 < pinnedLogLik bk t (x.1.1, x.1.2, x.2) then (1 : ℝ) else 0),
      Fintype.sum_prod_type]
    have hber : ∀ bb : Bool, (bernoulliBoolMeasure s).real {bb} = if bb = true then s else 1 - s :=
      fun bb => by cases bb <;> simp [bernoulliBoolMeasure_real_false hs1.le,
        bernoulliBoolMeasure_real_true hs0.le]
    simp_rw [hber]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ξ _ => ?_
    rw [plantedMeasure, plantedPartialMeasure_real_singleton hk.π_nonneg hk.M_nonneg ha_pos]
    have hZne := (hk.partialPartitionFn_pos g).ne'
    simp only [wG, wξ, partialGibbsProb, hZne, ↓reduceIte]
    field_simp [hZne, ha_pos.ne']
  have hll_sum' : ∑ g : RegPairing d n, wG g * ∑ ξ : Fin n → Bool, wξ ξ *
      ∑ σ : Fin n → Ω, ∑ σ' : Fin n → Ω,
        partialGibbsProb bk g t σ * partialGibbsProb bk g t σ' *
          (if b * (n : ℝ) / 4 < pinnedLogLik bk t (g, σ', ξ) then (1 : ℝ) else 0) =
      P.real {x | b * (n : ℝ) / 4 < pinnedLogLik bk t (x.1.1, x.1.2, x.2)} := by
    rw [← hll_sum]
    refine Finset.sum_congr rfl fun g _ => congrArg (wG g * ·)
      (Finset.sum_congr rfl fun ξ _ => congrArg (wξ ξ * ·) ?_)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hstep := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ (_ : ξ ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) =>
        Finset.sum_le_sum fun σ' (_ : σ' ∈ Finset.univ) =>
          mul_le_mul_of_nonneg_left (hdecomp_pt g ξ σ σ')
            (mul_nonneg (hμ_nn g σ) (hμ_nn g σ'))) (hwξ_nn ξ)) (hwG_nn g)
  simp_rw [mul_add, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib,
    mul_add, Finset.sum_add_distrib] at hstep
  have hT1 : ∑ g : RegPairing d n, wG g * ∑ ξ : Fin n → Bool, wξ ξ *
      ∑ σ : Fin n → Ω, ∑ σ' : Fin n → Ω,
        partialGibbsProb bk g t σ * partialGibbsProb bk g t σ' *
          (if Bad σ σ' ∧ ¬ H ξ σ σ' then (1 : ℝ) else 0) ≤
      2 * Real.exp (-b * (n : ℝ)) := by
    calc _ = ∑ g : RegPairing d n, wG g * ∑ σ : Fin n → Ω, ∑ σ' : Fin n → Ω,
            partialGibbsProb bk g t σ * partialGibbsProb bk g t σ' *
              (if Bad σ σ' then ∑ ξ ∈ Finset.univ.filter (fun ξ => ¬ H ξ σ σ'), wξ ξ else 0) := by
          refine Finset.sum_congr rfl fun g _ => congrArg (wG g * ·) ?_
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun σ' _ => ?_
          by_cases hB : Bad σ σ'
          · simp only [hB, true_and, ↓reduceIte, Finset.mul_sum, Finset.sum_filter]
            exact Finset.sum_congr rfl fun ξ _ => by split_ifs <;> ring
          · simp [hB]
      _ ≤ ∑ g : RegPairing d n, wG g * ∑ σ : Fin n → Ω, ∑ σ' : Fin n → Ω,
            partialGibbsProb bk g t σ * partialGibbsProb bk g t σ' *
              (2 * Real.exp (-b * (n : ℝ))) :=
          Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun σ' _ =>
              mul_le_mul_of_nonneg_left (by
                split_ifs with hB
                · exact hpiece1 σ σ' hB
                · positivity)
                (mul_nonneg (hμ_nn g σ) (hμ_nn g σ'))) (hwG_nn g)
      _ = 2 * Real.exp (-b * (n : ℝ)) := by
          have hinner : ∀ g : RegPairing d n, ∑ σ : Fin n → Ω, ∑ σ' : Fin n → Ω,
                partialGibbsProb bk g t σ * partialGibbsProb bk g t σ' *
                  (2 * Real.exp (-b * (n : ℝ))) = 2 * Real.exp (-b * (n : ℝ)) := fun g => by
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hμ_sum g, mul_one]
            rw [hμ_sum g, one_mul]
          simp_rw [hinner, ← Finset.sum_mul, hwG_sum, one_mul]
  have hT2 : ∑ g : RegPairing d n, wG g * ∑ ξ : Fin n → Bool, wξ ξ *
      ∑ σ : Fin n → Ω, ∑ σ' : Fin n → Ω,
        partialGibbsProb bk g t σ * partialGibbsProb bk g t σ' *
          (if H ξ σ σ' ∧ pinnedLogLik bk t (g, σ, ξ) + pinnedLogLik bk t (g, σ', ξ) ≤
              b * (n : ℝ) / 2 then (1 : ℝ) else 0) ≤
      2 * (Fintype.card Ω : ℝ) ^ 2 * Real.exp (-(b / 2) * (n : ℝ)) := by
    calc _ ≤ ∑ g : RegPairing d n, wG g * ∑ ξ : Fin n → Bool, wξ ξ *
            (Real.exp (b * (n : ℝ) / 2) * ∑ σ : Fin n → Ω, ∑ σ' : Fin n → Ω,
              (∏ v : Fin n, (bk.π (t : ℂ) (σ v)).re) *
                (∏ v : Fin n, (bk.π (t : ℂ) (σ' v)).re) *
                  (if H ξ σ σ' then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left
              (hpiece3 g ξ) (hwξ_nn ξ)) (hwG_nn g)
      _ = Real.exp (b * (n : ℝ) / 2) * ∑ ξ : Fin n → Bool, wξ ξ *
            ∑ σ : Fin n → Ω, ∑ σ' : Fin n → Ω,
              (∏ v : Fin n, (bk.π (t : ℂ) (σ v)).re) *
                (∏ v : Fin n, (bk.π (t : ℂ) (σ' v)).re) *
                  (if H ξ σ σ' then (1 : ℝ) else 0) := by
          rw [← Finset.sum_mul, hwG_sum, one_mul]
          simp_rw [mul_left_comm (wξ _) (Real.exp (b * (n : ℝ) / 2)), ← Finset.mul_sum]
      _ ≤ Real.exp (b * (n : ℝ) / 2) *
            (2 * (Fintype.card Ω : ℝ) ^ 2 * Real.exp (-b * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hpiece2 (Real.exp_pos _).le
      _ = 2 * (Fintype.card Ω : ℝ) ^ 2 * Real.exp (-(b / 2) * (n : ℝ)) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  rw [hll_sum, hll_sum'] at hstep
  have hsum_split : ∑ g : RegPairing d n, wG g * ∑ ξ : Fin n → Bool, wξ ξ *
      ∑ σ : Fin n → Ω, ∑ σ' : Fin n → Ω,
        partialGibbsProb bk g t σ * partialGibbsProb bk g t σ' *
          (if Bad σ σ' then (1 : ℝ) else 0) ≤
      2 * Real.exp (-b * (n : ℝ)) +
      2 * (Fintype.card Ω : ℝ) ^ 2 * Real.exp (-(b / 2) * (n : ℝ)) +
      2 * Real.exp (-c₀ * (n : ℝ)) := by linarith only [hstep, hT1, hT2, hll_tail]
  have hexp_all : 2 * Real.exp (-b * (n : ℝ)) +
      2 * (Fintype.card Ω : ℝ) ^ 2 * Real.exp (-(b / 2) * (n : ℝ)) +
      2 * Real.exp (-c₀ * (n : ℝ)) ≤ Real.exp (-(r₀ / 2) * (n : ℝ)) := by
    have hr1 : r₀ ≤ b / 2 := min_le_left (b / 2) c₀
    have hr2 : r₀ ≤ c₀ := min_le_right (b / 2) c₀
    have he1 : Real.exp (-b * (n : ℝ)) ≤ Real.exp (-r₀ * (n : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith only [hr1, hb_pos, hn_pos])
    have he2 : Real.exp (-(b / 2) * (n : ℝ)) ≤ Real.exp (-r₀ * (n : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith only [hr1, hn_pos])
    have he3 : Real.exp (-c₀ * (n : ℝ)) ≤ Real.exp (-r₀ * (n : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith only [hr2, hn_pos])
    have hCtot_le : Ctot ≤ Real.exp ((r₀ / 2) * (n : ℝ)) := by
      have hceil : 2 * Real.log Ctot / r₀ ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil _ ≤ n))
      have h1 : Real.log Ctot ≤ (r₀ / 2) * (n : ℝ) := by
        have h1' := (div_le_iff₀ hr₀_pos).mp hceil
        linarith only [h1', show (r₀ / 2) * (n : ℝ) = ((n : ℝ) * r₀) / 2 by ring]
      calc Ctot = Real.exp (Real.log Ctot) := (Real.exp_log (by linarith only [hCtot_ge1])).symm
        _ ≤ Real.exp ((r₀ / 2) * (n : ℝ)) := Real.exp_le_exp.mpr h1
    calc 2 * Real.exp (-b * (n : ℝ)) +
            2 * (Fintype.card Ω : ℝ) ^ 2 * Real.exp (-(b / 2) * (n : ℝ)) +
            2 * Real.exp (-c₀ * (n : ℝ))
        ≤ Ctot * Real.exp (-r₀ * (n : ℝ)) := by
          have h2 : 2 * (Fintype.card Ω : ℝ) ^ 2 * Real.exp (-(b / 2) * (n : ℝ)) ≤
              2 * (Fintype.card Ω : ℝ) ^ 2 * Real.exp (-r₀ * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left he2 (by positivity)
          dsimp only [Ctot]; linarith only [he1, h2, he3]
      _ ≤ Real.exp ((r₀ / 2) * (n : ℝ)) * Real.exp (-r₀ * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hCtot_le (Real.exp_pos _).le
      _ = Real.exp (-(r₀ / 2) * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  exact hlhs_eq.trans (hsum_split.trans hexp_all)

end ExplicitRateOverlap

end Papers.arxiv_2610_40510
