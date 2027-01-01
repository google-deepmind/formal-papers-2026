module

/-
Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0).
-/

public import Papers.arxiv_2610_40510.GraphTruncationPos

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Graph Truncation to Reinforced Small Subgraph Conditioning Bridge (Section 4.3 & Section 5.3)

Re-exports `GraphTruncationPos` (`PlantedOverlapExpHyp`,
`hardcore_truncation_and_zero_free_of_overlap`, `potts_pos_truncation_and_zero_free_of_overlap`)
and completes the proper `q`-coloring endpoint (`t = 0`, `q ≥ 3`, `d ≥ 3`):

* `PottsUniformOverlapExpHyp`: `x`-uniform quantitative planted overlap decay near `t = 0`
  (Lemma 5.6 uniform version, Appendix E.4 Step 3).
* `coloring_truncation_zero_free_and_rs_of_uniform_overlap`: Lemma 4.21 at `t = 0`, Theorem 5.1
  pointwise zero-freeness at `β = 0` (via shifted `TruncatedRSSCData`), and Lemma 4.26
  (`IsColorableWHP d q ∧ IsReplicaSymmetric (pottsKernel d q) d 0`).
-/

public section

namespace Papers.arxiv_2610_40510

open Complex Filter Matrix MeasureTheory Metric ProbabilityTheory Set Topology
open PaperLib.Probability.Combinatorics.BollobasWormaldShortCycles
open scoped BigOperators ENNReal Finset Matrix Kronecker ProbabilityTheory

/-! ### 1. Uniform Overlap Hypothesis and Coloring Endpoint (`t = 0`, `q ≥ 3`, `d ≥ 3`) -/

section ColoringEndpointRSSC

/-- Quantitative `x`-uniform planted exponential overlap decay near the proper-coloring endpoint
`t = 0` for the antiferromagnetic `q`-state Potts model (Lemma 5.6 uniform version, Appendix E.4
Step 3): for every overlap tolerance `η > 0`, there exist `x_star ∈ (0, 1]` and `c_γ > 0`
independent of `x` such that for every `x ∈ (0, x_star]`, the planted two-replica overlap tail
beyond `η` decays as `exp(-(c_γ * (1 + log (1 / x)) ^ (-2 : ℤ)) * n)`. -/
@[expose] def PottsUniformOverlapExpHyp (d q : ℕ) : Prop :=
  ∀ η : ℝ, 0 < η →
    ∃ x_star c_γ : ℝ, 0 < x_star ∧ x_star ≤ 1 ∧ 0 < c_γ ∧
      ∀ x ∈ Set.Ioc (0 : ℝ) x_star, ∀ᶠ n : ℕ in admissibleFilter d,
        ∫ y, (∑ σ : Fin n → Fin q, ∑ σ' : Fin n → Fin q,
          partialGibbsProb (pottsKernel d q) y.1 x σ *
            partialGibbsProb (pottsKernel d q) y.1 x σ' *
            if ∃ a b : Fin q, η < |empiricalOverlap σ σ' a b -
              ((pottsKernel d q).π (x : ℂ) a).re * ((pottsKernel d q).π (x : ℂ) b).re| then
              (1 : ℝ) else 0) ∂plantedMeasure d n (pottsKernel d q) x ≤
          Real.exp (-(c_γ * (1 + Real.log (1 / x)) ^ (-2 : ℤ)) * (n : ℝ))

private lemma tendsto_rrg_prescribedDegreeSet_rssc {d : ℕ} (hd : 3 ≤ d) :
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

/-- Given `ε > 0`, constructs an open overlap box `B` around `U_q ⊗ U_q` inside the `ε`-ball
together with all Lemma 4.21 holomorphic truncation bounds on a disk around `t = 0`. -/
private lemma coloring_truncation_on_box {d q : ℕ} (hd : 3 ≤ d) (hq : 3 ≤ q)
    (hKS : StrictKS (pottsKernel d q) d 0) (hov : PottsUniformOverlapExpHyp d q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (B : Set (Fin q → Fin q → ℝ)) (r γ M_a : ℝ) (E : ∀ n, Set (RegPairing d n))
      (pkg : LocalMomentsPkg (pottsKernel d q) d {z : ℂ | (q : ℂ) - 1 + z ≠ 0} 0 B),
      0 < r ∧ r < pkg.r₀ ∧ r ≤ 1 ∧ 0 < γ ∧ 0 < M_a ∧
      (∀ ρ : Fin q → Fin q → ℝ, (∑ a : Fin q, ∑ b : Fin q, ρ a b = 1) → ρ ∈ B →
        ∀ a b : Fin q, |ρ a b - 1 / (q : ℝ) ^ 2| < ε) ∧
      HasTruncBounds (pottsKernel d q) d B E 0 r γ M_a := by
  have hqq : 9 ≤ q * q := by nlinarith
  let k₂ : ℕ := q * q - 1
  have hk₂_card : Fintype.card (Fin q × Fin q) = k₂ + 1 := by
    simp only [Fintype.card_prod, Fintype.card_fin, k₂]; omega
  let e₂ : Fin (k₂ + 1) ≃ Fin q × Fin q := (Fintype.equivFinOfCardEq hk₂_card).symm
  have hqR : (3 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq
  have hπ0_eq : ∀ a : Fin q, ((pottsKernel d q).π (0 : ℂ) a).re = 1 / (q : ℝ) := fun a ↦ by
    have hdenC : (q : ℂ) - 1 + (0 : ℂ) ≠ 0 := by
      rw [add_zero]; exact_mod_cast (by linarith : (q : ℝ) - 1 ≠ 0)
    rw [pottsKernel_π d (by omega) hdenC a,
      show (1 : ℂ) / (q : ℂ) = ((1 / (q : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  have hπ0_sum : ∑ a : Fin q, ((pottsKernel d q).π (0 : ℂ) a).re = 1 := by
    simp only [hπ0_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      one_div, mul_inv_cancel₀ (by linarith : (q : ℝ) ≠ 0)]
  obtain ⟨δ₀, c_gap, hδ₀, hc_gap, hbox⟩ :=
    lem_local_profile_moments_potts hd (by omega) le_rfl zero_le_one hKS e₂
  let W : Set (Fin q → Fin q → ℝ) := {ρ | ∀ a b : Fin q, |ρ a b - 1 / (q : ℝ) ^ 2| < ε}
  have hW_open : IsOpen W := by
    have hEq : W = ⋂ p : Fin q × Fin q,
        {ρ : Fin q → Fin q → ℝ | |ρ p.1 p.2 - 1 / (q : ℝ) ^ 2| < ε} := by ext ρ; simp [W]
    rw [hEq]
    refine isOpen_iInter_of_finite fun p ↦ ?_
    have hcont : Continuous (fun ρ : Fin q → Fin q → ℝ ↦ ρ p.1 p.2) :=
      (continuous_apply p.2).comp (continuous_apply p.1)
    exact isOpen_lt (hcont.sub continuous_const).abs continuous_const
  have hW_mem : (fun a b : Fin q ↦ ((pottsKernel d q).π (0 : ℂ) a).re *
      ((pottsKernel d q).π (0 : ℂ) b).re) ∈ W := fun a b ↦ by
    simp only [hπ0_eq, show 1 / (q : ℝ) * (1 / (q : ℝ)) = 1 / (q : ℝ) ^ 2 by ring, sub_self,
      abs_zero, hε]
  obtain ⟨a, b, hx_mem, hbox_sub, hbox_W⟩ :=
    exists_openOverlapBox_centered e₂ hπ0_sum hδ₀ hW_open hW_mem
  let B : Set (Fin q → Fin q → ℝ) := openOverlapBox e₂ a b
  obtain ⟨η, hη_pos, hη_sub⟩ :=
    rssc_exists_eta_of_mem_openBox (by dsimp only [k₂]; omega) e₂
      (fun c ↦ ((pottsKernel d q).π (0 : ℂ) c).re) hx_mem
  obtain ⟨r₀, sqrtDetR₁, sqrtDetTensor, hr₀, hr₀_U₀, hsqrtR₁_diff, hsqrtT_diff, _, hsqrtR₁_pos,
      hsqrtT_pos, _, hsqrtT_sq, _, _, hfirst_lim, hfirst_ne, hratio_lim, hgap_er⟩ :=
    hbox a b hx_mem hbox_sub
  let pkg : LocalMomentsPkg (pottsKernel d q) d {z : ℂ | (q : ℂ) - 1 + z ≠ 0} 0 B :=
    ⟨r₀, sqrtDetR₁, sqrtDetTensor, hr₀, hr₀_U₀, hsqrtR₁_diff, hsqrtT_diff, hsqrtR₁_pos,
      hsqrtT_pos, hsqrtT_sq, hfirst_lim, hfirst_ne, hratio_lim⟩
  obtain ⟨x_ov, c_ov, hx_ov0, hx_ov1, hc_ov, hov_bd⟩ := hov η hη_pos
  let x_star : ℝ := min x_ov (r₀ / 2)
  have hx_star0 : 0 < x_star := lt_min hx_ov0 (half_pos hr₀)
  have hx_star1 : x_star ≤ 1 := (min_le_left _ _).trans hx_ov1
  have hx_star_lt : x_star < r₀ := (min_le_right _ _).trans_lt (half_lt_self hr₀)
  obtain ⟨c_star, C_star, M_a, hc_star, hC_star, hM_a, hcomp_bds⟩ :=
    rssc_localMoments_compact_bounds pkg (r_sub := x_star) hx_star0 hx_star_lt
  have hπx_eq : ∀ x : ℝ, 0 < x → ∀ c : Fin q,
      ((pottsKernel d q).π (x : ℂ) c).re = ((pottsKernel d q).π (0 : ℂ) c).re := fun x hx0 c ↦ by
    have hdenC : (q : ℂ) - 1 + (x : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (q : ℝ) - 1 + x ≠ 0)
    rw [pottsKernel_π d (by omega) hdenC c,
      show (1 : ℂ) / (q : ℂ) = ((1 / (q : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re,
      hπ0_eq c]
  have hgap_unif : ∀ x ∈ Set.Ioc (0 : ℝ) x_star,
      ∀ (ρ : Fin q × Fin q → ℝ) (Q : (Fin q × Fin q) → (Fin q × Fin q) → ℝ),
        IsEdgeMarginal ρ Q → (fun a b ↦ ρ (a, b)) ∈ B →
        (∀ p q', ((pottsKernel d q).P (x : ℂ) p.1 q'.1).re *
            ((pottsKernel d q).P (x : ℂ) p.2 q'.2).re = 0 → Q p q' = 0) →
        profileBetheRate d
          (fun p ↦ ((pottsKernel d q).π (x : ℂ) p.1).re * ((pottsKernel d q).π (x : ℂ) p.2).re)
          (fun p q' ↦ ((pottsKernel d q).P (x : ℂ) p.1 q'.1).re *
            ((pottsKernel d q).P (x : ℂ) p.2 q'.2).re) ρ Q ≤
          -c_gap * ((∑ p : Fin q × Fin q,
              (ρ p - ((pottsKernel d q).π (x : ℂ) p.1).re *
                ((pottsKernel d q).π (x : ℂ) p.2).re) ^ 2) +
            ∑ p : Fin q × Fin q, ∑ q' : Fin q × Fin q,
              (Q p q' - ((pottsKernel d q).P (x : ℂ) p.1 q'.1).re *
                ((pottsKernel d q).P (x : ℂ) p.2 q'.2).re) ^ 2) := by
    intro x hx ρ Q hmarg hρB hsupp
    have hk := safeBetheKernel_potts d (q := q) (by omega) hx.1 (hx.2.trans hx_star1)
    have hx_ball : (x : ℂ) ∈ Metric.ball (0 : ℂ) r₀ := by
      rw [Metric.mem_ball, Complex.dist_eq, sub_zero, Complex.norm_real,
        Real.norm_of_nonneg hx.1.le]
      exact hx.2.trans_lt hx_star_lt
    have hP_nn : ∀ a b : Fin q, 0 ≤ ((pottsKernel d q).P (x : ℂ) a b).re := fun a b ↦ by
      rw [hk.P_eq a b]; exact mul_nonneg (mul_nonneg (hk.π_nonneg a) (hk.π_nonneg b))
        (hk.M_nonneg a b)
    have h1 := hgap_er x x hx_ball hx_ball hk.P_real hk.P_real hP_nn hP_nn ρ Q hmarg hρB
    rw [pairedBetheRateEReal, profileBetheRateEReal, ite_eq_left hsupp] at h1
    exact EReal.coe_le_coe_iff.mp h1
  have hadm_ev : ∀ᶠ n : ℕ in admissibleFilter d, AdmissibleN d n :=
    Filter.mem_inf_of_right (Filter.mem_principal_self _)
  have hmom_ov : ∀ x ∈ Set.Ioc (0 : ℝ) x_star, ∀ᶠ n : ℕ in admissibleFilter d,
      c_star ≤ partialLocalSecondMomentMean d n (pottsKernel d q) B x ∧
      partialLocalSecondMomentMean d n (pottsKernel d q) B x /
        (partialFirstMoment d n (d * n / 2) (pottsKernel d q) x) ^ 2 ≤ C_star ∧
      (open scoped Classical in
        ∫ y, (∑ τ : Fin n → Fin q,
          if empiricalOverlap y.2 τ ∉ B then partialGibbsProb (pottsKernel d q) y.1 x τ else 0)
          ∂plantedMeasure d n (pottsKernel d q) x) ≤
        Real.exp (-2 * ((c_ov / 2) * (1 + Real.log (1 / x)) ^ (-2 : ℤ)) * (n : ℝ)) := by
    intro x hx
    have hk := safeBetheKernel_potts d (q := q) (by omega) hx.1 (hx.2.trans hx_star1)
    have hx_K : (x : ℂ) ∈ Metric.closedBall (0 : ℂ) x_star := by
      rw [Metric.mem_closedBall, Complex.dist_eq, sub_zero, Complex.norm_real,
        Real.norm_of_nonneg hx.1.le]
      exact hx.2
    filter_upwards [hcomp_bds, hov_bd x ⟨hx.1, hx.2.trans (min_le_left _ _)⟩, hadm_ev]
      with n hcb hov_n hadm
    obtain ⟨hS_ge, hCn_le, _⟩ := hcb hx_K hk
    refine ⟨hS_ge, hCn_le, ?_⟩
    have hη_x : ∀ ρ : Fin q → Fin q → ℝ, ρ ∉ B →
        ∃ a b : Fin q, η < |ρ a b - ((pottsKernel d q).π (x : ℂ) a).re *
          ((pottsKernel d q).π (x : ℂ) b).re| := fun ρ hnot ↦ by
      simp_rw [hπx_eq x hx.1]; exact hη_sub ρ hnot
    refine (rssc_planted_nonB_overlap_le_two_replica hadm.2.2 hk B hη_x).trans ?_
    have heq : Real.exp (-(c_ov * (1 + Real.log (1 / x)) ^ (-2 : ℤ)) * (n : ℝ)) =
        Real.exp (-2 * ((c_ov / 2) * (1 + Real.log (1 / x)) ^ (-2 : ℤ)) * (n : ℝ)) := by
      congr 1; ring
    rw [← heq]
    convert hov_n
  have ha_ratio : ∀ x ∈ Set.Ioc (0 : ℝ) x_star, ∀ᶠ n : ℕ in admissibleFilter d,
      ∀ z ∈ Metric.ball (0 : ℂ) x_star,
        partialFirstMoment d n (d * n / 2) (pottsKernel d q) x ≤
          M_a * ‖cmFirstMoment d n (pottsKernel d q) z‖ := fun x hx ↦ by
    have hk := safeBetheKernel_potts d (q := q) (by omega) hx.1 (hx.2.trans hx_star1)
    have hx_K : (x : ℂ) ∈ Metric.closedBall (0 : ℂ) x_star := by
      rw [Metric.mem_closedBall, Complex.dist_eq, sub_zero, Complex.norm_real,
        Real.norm_of_nonneg hx.1.le]
      exact hx.2
    filter_upwards [hcomp_bds] with n hcb z hz
    exact (hcb hx_K hk).2.2 z (Metric.ball_subset_closedBall hz)
  obtain ⟨r, γ, hr, hr_le, hγ, E, htrunc⟩ :=
    holomorphic_truncation_at_zero_of_uniform_family hd hq hx_star0 hx_star1 hc_star hC_star hc_gap
      (half_pos hc_ov) hM_a B hgap_unif hmom_ov ha_ratio
  exact ⟨B, r, γ, M_a, E, pkg, hr, hr_le.trans_lt hx_star_lt, hr_le.trans hx_star1,
    hγ, hM_a, hbox_W, htrunc⟩

/-- `(B6)` bad-overlap tail decay for `TruncatedRealSSCData` at `t = 0`. -/
private lemma coloring_badOverlap_tendsto_zero {d q : ℕ} {B : Set (Fin q → Fin q → ℝ)}
    {E : ∀ n, Set (RegPairing d n)} {ε r γ M_a : ℝ} (hr : 0 < r) (hγ : 0 < γ)
    (hP_rn : ∀ a b : Fin q,
      ((pottsKernel d q).P (0 : ℂ) a b).im = 0 ∧ 0 ≤ ((pottsKernel d q).P (0 : ℂ) a b).re)
    (hπ_re : ∀ a : Fin q, 0 < ((pottsKernel d q).π (0 : ℂ) a).re)
    (hA_rn : ∀ n, (cmFirstMoment d n (pottsKernel d q) 0).im = 0 ∧
      0 ≤ (cmFirstMoment d n (pottsKernel d q) 0).re)
    (hAn_norm : ∀ n, ‖truncatedFirstMoment (pottsKernel d q) (E n) 0‖ =
      ∫ g, truncatedRealZ (pottsKernel d q) (E n) g 0 ∂cmMeasure d n)
    (ha_pos : ∀ᶠ n in admissibleFilter d, 0 < (cmFirstMoment d n (pottsKernel d q) 0).re)
    (hbox_W : ∀ ρ : Fin q → Fin q → ℝ, (∑ a : Fin q, ∑ b : Fin q, ρ a b = 1) → ρ ∈ B →
      ∀ a b : Fin q, |ρ a b - 1 / (q : ℝ) ^ 2| < ε)
    (htrunc : HasTruncBounds (pottsKernel d q) d B E 0 r γ M_a) :
    Tendsto (fun n ↦
      (open scoped Classical in
        ∫ g, (if g ∈ E n then badOverlapPairSum (pottsKernel d q) 0
          (fun _ _ ↦ 1 / ((q : ℝ) ^ 2)) ε g else 0) ∂cmMeasure d n) /
        (∫ g, truncatedRealZ (pottsKernel d q) (E n) g 0 ∂cmMeasure d n) ^ 2)
      (admissibleFilter d) (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (rssc_tendsto_norm_exp_neg_mul_zero (d := d) (C := 4 * M_a ^ 2) hγ)
  · exact Eventually.of_forall fun n ↦ div_nonneg (integral_nonneg fun g ↦ by
      split_ifs
      · exact Finset.sum_nonneg fun σ _ ↦ Finset.sum_nonneg fun τ _ ↦ by
          split_ifs
          · exact mul_nonneg
              (normConfigWeightPairing_real_nonneg_of_P_nonneg (pottsKernel d q) g hP_rn hπ_re σ).2
              (normConfigWeightPairing_real_nonneg_of_P_nonneg (pottsKernel d q) g hP_rn hπ_re τ).2
          · exact le_rfl
      · exact le_rfl) (sq_nonneg _)
  · have hadm_ev : ∀ᶠ n : ℕ in admissibleFilter d, AdmissibleN d n :=
      Filter.mem_inf_of_right (Filter.mem_principal_self _)
    have hexp1 := (rssc_tendsto_norm_exp_neg_mul_zero (d := d) (C := M_a) hγ).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    have htrunc0 := htrunc.mono fun _ hn ↦
      hn 0 (Metric.mem_ball_self hr) 0 (Metric.mem_ball_self hr)
    filter_upwards [htrunc0, ha_pos, hexp1, hadm_ev] with n htr hpos he1 hadm
    have hn1 : 1 ≤ n := by have := hadm.2.1; omega
    have hA_norm := rssc_complex_norm_eq_re (hA_rn n).1 hpos.le
    have hhalf : (1 / 2 : ℝ) * (cmFirstMoment d n (pottsKernel d q) 0).re ≤
        ∫ g, truncatedRealZ (pottsKernel d q) (E n) g 0 ∂cmMeasure d n := by
      rw [← hAn_norm n, ← hA_norm]
      have h1 : ‖truncatedFirstMoment (pottsKernel d q) (E n) 0 -
            cmFirstMoment d n (pottsKernel d q) 0‖ ≤
          M_a * Real.exp (-γ * (n : ℝ)) * ‖cmFirstMoment d n (pottsKernel d q) 0‖ := htr.1
      have htri : ‖cmFirstMoment d n (pottsKernel d q) 0‖ -
            ‖truncatedFirstMoment (pottsKernel d q) (E n) 0 -
              cmFirstMoment d n (pottsKernel d q) 0‖ ≤
          ‖truncatedFirstMoment (pottsKernel d q) (E n) 0‖ := by
        rw [norm_sub_rev]
        simpa only [sub_sub_cancel] using norm_sub_norm_le (cmFirstMoment d n (pottsKernel d q) 0)
          (cmFirstMoment d n (pottsKernel d q) 0 - truncatedFirstMoment (pottsKernel d q) (E n) 0)
      have hbd := mul_le_mul_of_nonneg_right he1.le
        (norm_nonneg (cmFirstMoment d n (pottsKernel d q) 0))
      linarith
    have hsq_ge : (1 / 4 : ℝ) * (cmFirstMoment d n (pottsKernel d q) 0).re ^ 2 ≤
        (∫ g, truncatedRealZ (pottsKernel d q) (E n) g 0 ∂cmMeasure d n) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hhalf 2; linarith
    have hpw : ∀ g : RegPairing d n,
        (open scoped Classical in if g ∈ E n then badOverlapPairSum (pottsKernel d q) 0
          (fun _ _ ↦ 1 / ((q : ℝ) ^ 2)) ε g else 0) ≤
        (open scoped Classical in if g ∈ E n then
          (normPartitionFnPairing (pottsKernel d q) g 0 *
            normPartitionFnPairing (pottsKernel d q) g 0 -
            localSecondMomentPairing (pottsKernel d q) B g 0 0).re else 0) := fun g ↦ by
      classical
      split_ifs
      · have htot : normPartitionFnPairing (pottsKernel d q) g 0 *
              normPartitionFnPairing (pottsKernel d q) g 0 -
              localSecondMomentPairing (pottsKernel d q) B g 0 0 =
            ∑ p ∈ Finset.univ.filter (fun p : (Fin n → Fin q) × (Fin n → Fin q) ↦
                empiricalOverlap p.1 p.2 ∉ B),
              normConfigWeightPairing (pottsKernel d q) g 0 p.1 *
                normConfigWeightPairing (pottsKernel d q) g 0 p.2 := by
          have hmul : normPartitionFnPairing (pottsKernel d q) g 0 *
                normPartitionFnPairing (pottsKernel d q) g 0 =
              ∑ p : (Fin n → Fin q) × (Fin n → Fin q),
                normConfigWeightPairing (pottsKernel d q) g 0 p.1 *
                  normConfigWeightPairing (pottsKernel d q) g 0 p.2 := by
            unfold normPartitionFnPairing
            rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
          rw [hmul, localSecondMomentPairing,
            ← Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun p : (Fin n → Fin q) × (Fin n → Fin q) ↦ empiricalOverlap p.1 p.2 ∈ B)]
          ring
        have hdiff_re : (normPartitionFnPairing (pottsKernel d q) g 0 *
              normPartitionFnPairing (pottsKernel d q) g 0 -
              localSecondMomentPairing (pottsKernel d q) B g 0 0).re =
            ∑ σ : Fin n → Fin q, ∑ τ : Fin n → Fin q,
              if empiricalOverlap σ τ ∉ B then
                (normConfigWeightPairing (pottsKernel d q) g 0 σ).re *
                  (normConfigWeightPairing (pottsKernel d q) g 0 τ).re
              else 0 := by
          rw [htot, Complex.re_sum, Finset.sum_filter, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
          have h1 := normConfigWeightPairing_real_nonneg_of_P_nonneg (pottsKernel d q) g hP_rn
            hπ_re σ
          have h2 := normConfigWeightPairing_real_nonneg_of_P_nonneg (pottsKernel d q) g hP_rn
            hπ_re τ
          rw [Complex.ofReal_zero] at h1 h2
          split_ifs <;> simp [Complex.mul_re, h1.1, h2.1]
        rw [hdiff_re, badOverlapPairSum]
        refine Finset.sum_le_sum fun σ _ ↦ Finset.sum_le_sum fun τ _ ↦ ?_
        have h1 := normConfigWeightPairing_real_nonneg_of_P_nonneg (pottsKernel d q) g hP_rn
          hπ_re σ
        have h2 := normConfigWeightPairing_real_nonneg_of_P_nonneg (pottsKernel d q) g hP_rn
          hπ_re τ
        rw [Complex.ofReal_zero] at h1 h2
        by_cases hbad : ∃ a b : Fin q, ε ≤ |empiricalOverlap σ τ a b - 1 / (q : ℝ) ^ 2|
        · have hnotB : empiricalOverlap σ τ ∉ B := fun hmem ↦ by
            obtain ⟨a, b, hab⟩ := hbad
            have hlt := hbox_W (empiricalOverlap σ τ) (rssc_empiricalOverlap_sum_eq_one hn1 σ τ)
              hmem a b
            linarith
          simp only [hbad, hnotB, not_false_eq_true, ↓reduceIte]; exact le_rfl
        · simp only [hbad, ↓reduceIte]
          split_ifs <;> first | exact mul_nonneg h1.2 h2.2 | exact le_rfl
      · exact le_rfl
    have hre_int : (∫ g, (open scoped Classical in if g ∈ E n then
          (normPartitionFnPairing (pottsKernel d q) g 0 *
            normPartitionFnPairing (pottsKernel d q) g 0 -
            localSecondMomentPairing (pottsKernel d q) B g 0 0).re else 0) ∂cmMeasure d n) =
        (open scoped Classical in ∫ g, (if g ∈ E n then
          normPartitionFnPairing (pottsKernel d q) g 0 *
            normPartitionFnPairing (pottsKernel d q) g 0 -
            localSecondMomentPairing (pottsKernel d q) B g 0 0 else 0) ∂cmMeasure d n).re := by
      rw [cmMeasure, SimpleGraph.configPairingMeasure_def, Finset.integral_uniformOn_finset,
        Finset.integral_uniformOn_finset, Complex.real_smul, smul_eq_mul, Complex.re_ofReal_mul,
        Complex.re_sum]
      congr 1; refine Finset.sum_congr rfl fun g _ ↦ ?_; split_ifs <;> simp
    have hint_le : (∫ g, (open scoped Classical in if g ∈ E n then
          badOverlapPairSum (pottsKernel d q) 0 (fun _ _ ↦ 1 / ((q : ℝ) ^ 2)) ε g else 0)
          ∂cmMeasure d n) ≤
        M_a ^ 2 * Real.exp (-γ * (n : ℝ)) * (cmFirstMoment d n (pottsKernel d q) 0).re ^ 2 := by
      calc (∫ g, (open scoped Classical in if g ∈ E n then
              badOverlapPairSum (pottsKernel d q) 0 (fun _ _ ↦ 1 / ((q : ℝ) ^ 2)) ε g else 0)
              ∂cmMeasure d n)
          ≤ ∫ g, (open scoped Classical in if g ∈ E n then
              (normPartitionFnPairing (pottsKernel d q) g 0 *
                normPartitionFnPairing (pottsKernel d q) g 0 -
                localSecondMomentPairing (pottsKernel d q) B g 0 0).re else 0)
              ∂cmMeasure d n := rssc_integral_cmMeasure_mono hpw
        _ ≤ ‖open scoped Classical in ∫ g, (if g ∈ E n then
              normPartitionFnPairing (pottsKernel d q) g 0 *
                normPartitionFnPairing (pottsKernel d q) g 0 -
                localSecondMomentPairing (pottsKernel d q) B g 0 0 else 0)
              ∂cmMeasure d n‖ := hre_int ▸ Complex.re_le_norm _
        _ ≤ M_a ^ 2 * Real.exp (-γ * (n : ℝ)) *
              ‖cmFirstMoment d n (pottsKernel d q) 0 *
                cmFirstMoment d n (pottsKernel d q) 0‖ := htr.2.2
        _ = M_a ^ 2 * Real.exp (-γ * (n : ℝ)) *
              (cmFirstMoment d n (pottsKernel d q) 0).re ^ 2 := by rw [norm_mul, hA_norm, ← sq]
    calc (∫ g, (open scoped Classical in if g ∈ E n then
            badOverlapPairSum (pottsKernel d q) 0 (fun _ _ ↦ 1 / ((q : ℝ) ^ 2)) ε g else 0)
            ∂cmMeasure d n) /
          (∫ g, truncatedRealZ (pottsKernel d q) (E n) g 0 ∂cmMeasure d n) ^ 2
        ≤ (M_a ^ 2 * Real.exp (-γ * (n : ℝ)) *
            (cmFirstMoment d n (pottsKernel d q) 0).re ^ 2) /
          ((1 / 4 : ℝ) * (cmFirstMoment d n (pottsKernel d q) 0).re ^ 2) :=
          div_le_div₀ (by positivity) hint_le (by positivity) hsq_ge
      _ = 4 * M_a ^ 2 * Real.exp (-γ * (n : ℝ)) := by field_simp [hpos.ne']

/-- Proves `Nonempty (TruncatedRealSSCData (pottsKernel d q) d 0 (fun _ _ ↦ 1 / q²) ε)` for every
`ε > 0` from `StrictKS` and `PottsUniformOverlapExpHyp`. -/
private lemma coloring_truncatedRealSSCData_nonempty {d q : ℕ} (hd : 3 ≤ d) (hq : 3 ≤ q)
    (hKS : StrictKS (pottsKernel d q) d 0) (hov : PottsUniformOverlapExpHyp d q)
    {ε : ℝ} (hε : 0 < ε) :
    Nonempty (TruncatedRealSSCData (pottsKernel d q) d 0 (fun _ _ ↦ 1 / ((q : ℝ) ^ 2)) ε) := by
  have hreal0 := rssc_potts_real_kernel_data (d := d) (q := q) (by omega) le_rfl zero_le_one hKS
  obtain ⟨B, r, γ, M_a, E, pkg, hr, _, _, hγ, hM_a, hbox_W, htrunc⟩ :=
    coloring_truncation_on_box hd hq hKS hov hε
  obtain ⟨hZ_real, hA_rn, hre_pos, hlim_re⟩ :=
    rssc_real_firstMoment_limit_pos hd pkg (Metric.mem_ball_self pkg.hr₀) hreal0
  obtain ⟨π₀, P₀, hP_eq, hP_nn, hπ_pos, hπ_sum, hP_symm, hrow, hnonpos, _⟩ := hreal0
  have hZ_real0 : ∀ n (g : RegPairing d n),
      (normPartitionFnPairing (pottsKernel d q) g 0).im = 0 ∧
      0 ≤ (normPartitionFnPairing (pottsKernel d q) g 0).re := by
    simpa only [Complex.ofReal_zero] using hZ_real
  have hA_rn0 : ∀ n, (cmFirstMoment d n (pottsKernel d q) 0).im = 0 ∧
      0 ≤ (cmFirstMoment d n (pottsKernel d q) 0).re := by
    simpa only [Complex.ofReal_zero] using hA_rn
  have hP_rn : ∀ a b : Fin q,
      ((pottsKernel d q).P (0 : ℂ) a b).im = 0 ∧ 0 ≤ ((pottsKernel d q).P (0 : ℂ) a b).re :=
    fun a b ↦ by
      have heq := hP_eq a b; rw [Complex.ofReal_zero] at heq
      rw [heq, Complex.ofReal_im, Complex.ofReal_re]; exact ⟨rfl, hP_nn a b⟩
  have hπ_re : ∀ a : Fin q, 0 < ((pottsKernel d q).π (0 : ℂ) a).re := fun a ↦ by
    have hπC : (pottsKernel d q).π (0 : ℂ) a = (π₀ a : ℂ) := by
      have heq : ∀ b, (pottsKernel d q).P (0 : ℂ) a b = (P₀ a b : ℂ) := fun b ↦ by
        simpa using hP_eq a b
      simp only [BetheKernel.π, heq, ← Complex.ofReal_sum, hrow a]
    rw [hπC, Complex.ofReal_re]; exact hπ_pos a
  have ha_pos := hlim_re.eventually (lt_mem_nhds hre_pos)
  have ha_pos0 : ∀ᶠ n in admissibleFilter d, 0 < (cmFirstMoment d n (pottsKernel d q) 0).re := by
    simpa only [Complex.ofReal_zero] using ha_pos
  have htrunc0 := htrunc.mono fun _ hn ↦ hn 0 (Metric.mem_ball_self hr) 0 (Metric.mem_ball_self hr)
  have hAn_cast : ∀ n, truncatedFirstMoment (pottsKernel d q) (E n) 0 =
      ((∫ g, truncatedRealZ (pottsKernel d q) (E n) g 0 ∂cmMeasure d n : ℝ) : ℂ) := fun n ↦ by
    rw [truncatedFirstMoment, ← rssc_integral_cmMeasure_ofReal]
    refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
    dsimp only; unfold truncatedNormZ truncatedRealZ
    split_ifs
    · exact Complex.ext rfl (by rw [Complex.ofReal_im, (hZ_real0 n g).1])
    · simp
  have hAn_nn : ∀ n, 0 ≤ ∫ g, truncatedRealZ (pottsKernel d q) (E n) g 0 ∂cmMeasure d n := fun n ↦
    integral_nonneg fun g ↦ by
      unfold truncatedRealZ; split_ifs <;> first | exact (hZ_real0 n g).2 | exact le_rfl
  have hAn_norm : ∀ n, ‖truncatedFirstMoment (pottsKernel d q) (E n) 0‖ =
      ∫ g, truncatedRealZ (pottsKernel d q) (E n) g 0 ∂cmMeasure d n := fun n ↦ by
    rw [hAn_cast n, Complex.norm_real, Real.norm_of_nonneg (hAn_nn n)]
  have hmem0 : (((0 : ℝ) : ℂ), ((0 : ℝ) : ℂ)) ∈
      Metric.ball ((0 : ℝ) : ℂ) pkg.r₀ ×ˢ Metric.ball ((0 : ℝ) : ℂ) pkg.r₀ :=
    ⟨Metric.mem_ball_self pkg.hr₀, Metric.mem_ball_self pkg.hr₀⟩
  have hdet0 := rssc_det_one_sub_tensorCenteredKernel_eq_ofReal (d := d) hP_eq hrow
  have hsq0 := pkg.hsqrtT_sq (((0 : ℝ) : ℂ), ((0 : ℝ) : ℂ)) hmem0
  have hsqrt_eq := (eq_ofReal_sqrt_of_sq_eq_of_re_pos (pkg.hsqrtT_pos _ hmem0).1
    (hsq0.trans hdet0)).2
  have hlim_val : ‖(pkg.sqrtDetTensor (((0 : ℝ) : ℂ), ((0 : ℝ) : ℂ)))⁻¹‖ =
      Real.exp (∑' k : ℕ, cyclePoissonMean d (k + 1) *
        (cycleFactorDelta (pottsKernel d q) (k + 1) ((0 : ℝ) : ℂ)).re ^ 2) := by
    rw [hsqrt_eq, ← Complex.ofReal_inv, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      inv_sqrt_det_one_sub_kronecker_eq_exp_tsum_cycleFactorDelta (Nat.le_of_succ_le hd) hP_eq
        hπ_pos hπ_sum hP_symm hrow hKS]
  have hrat_tend : Tendsto (fun n ↦
      ‖cmLocalSecondMoment d n (pottsKernel d q) B ((0 : ℝ) : ℂ) ((0 : ℝ) : ℂ) /
        (cmFirstMoment d n (pottsKernel d q) ((0 : ℝ) : ℂ) *
          cmFirstMoment d n (pottsKernel d q) ((0 : ℝ) : ℂ))‖)
      (admissibleFilter d)
      (𝓝 (Real.exp (∑' k : ℕ, cyclePoissonMean d (k + 1) *
        (cycleFactorDelta (pottsKernel d q) (k + 1) ((0 : ℝ) : ℂ)).re ^ 2))) := by
    rw [← hlim_val]
    exact ((pkg.hratio_lim.tendsto_at hmem0).mono_left (admissibleFilter_le_evenProdFilter d)).norm
  have htrunc0_cast : ∀ᶠ n in admissibleFilter d,
      ‖(∫ g, truncatedPartitionFn (pottsKernel d q) (E n) g ((0 : ℝ) : ℂ) ∂cmMeasure d n) -
          cmFirstMoment d n (pottsKernel d q) ((0 : ℝ) : ℂ)‖ ≤
        M_a * Real.exp (-γ * (n : ℝ)) * ‖cmFirstMoment d n (pottsKernel d q) ((0 : ℝ) : ℂ)‖ ∧
      ‖(∫ g, truncatedPartitionFn (pottsKernel d q) (E n) g ((0 : ℝ) : ℂ) *
            truncatedPartitionFn (pottsKernel d q) (E n) g ((0 : ℝ) : ℂ) ∂cmMeasure d n) -
          cmLocalSecondMoment d n (pottsKernel d q) B ((0 : ℝ) : ℂ) ((0 : ℝ) : ℂ)‖ ≤
        M_a ^ 2 * Real.exp (-γ * (n : ℝ)) *
          ‖cmFirstMoment d n (pottsKernel d q) ((0 : ℝ) : ℂ) *
            cmFirstMoment d n (pottsKernel d q) ((0 : ℝ) : ℂ)‖ := by
    simpa only [Complex.ofReal_zero] using htrunc0.mono fun _ h ↦ ⟨h.1, h.2.1⟩
  obtain ⟨hAn_pos_ev, hB4_norm⟩ := rssc_second_moment_ratio_upper_of_truncation hγ hZ_real ha_pos
    hrat_tend htrunc0_cast
  have hsum_ne := potts_zero_cycleFactor_real_summable_and_ne_zero hd hq hKS
  have htail := rssc_missing_mass_tail_of_truncation hγ hM_a hZ_real (fun n ↦ (hA_rn n).1) ha_pos
    (htrunc0_cast.mono fun _ h ↦ h.1)
  have hA_pos : ∀ᶠ n in admissibleFilter d,
      0 < ∫ g, truncatedRealZ (pottsKernel d q) (E n) g 0 ∂cmMeasure d n :=
    hAn_pos_ev.mono fun n hn ↦ by
      rw [Complex.ofReal_zero] at hn; rwa [← hAn_norm n]
  refine ⟨⟨E, hA_pos, fun m j ↦ ?_, hsum_ne.1, fun η hη ↦ ?_, hsum_ne.2,
    coloring_badOverlap_tendsto_zero hr hγ hP_rn hπ_re hA_rn0 hAn_norm ha_pos0 hbox_W htrunc⟩⟩
  · have ha_lb : ∃ c_a > (0 : ℝ), ∀ᶠ n in admissibleFilter d,
        c_a ≤ (cmFirstMoment d n (pottsKernel d q) ((0 : ℝ) : ℂ)).re :=
      ⟨((pkg.sqrtDetR₁ ((0 : ℝ) : ℂ))⁻¹).re / 2, half_pos hre_pos,
        (hlim_re.eventually (lt_mem_nhds (half_lt_self hre_pos))).mono fun _ h ↦ h.le⟩
    exact truncated_short_cycle_factorial_moments_real hZ_real ha_pos E htail
      (weighted_short_cycle_factorial_moments_equiv hd hP_eq hP_nn hπ_pos hπ_sum hP_symm hrow
        hnonpos ha_lb j)
  · filter_upwards [hB4_norm η hη] with n hn
    rw [Complex.ofReal_zero] at hn
    have hsq_eq : (∫ g, (truncatedRealZ (pottsKernel d q) (E n) g 0) ^ 2 ∂cmMeasure d n) =
        ∫ g, ‖truncatedNormZ (pottsKernel d q) (E n) g 0‖ ^ 2 ∂cmMeasure d n := by
      refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
      dsimp only; unfold truncatedRealZ truncatedNormZ
      split_ifs
      · rw [rssc_complex_norm_eq_re (hZ_real0 n g).1 (hZ_real0 n g).2, Complex.ofReal_zero]
      · simp
    rwa [hsq_eq, ← hAn_norm n]

/-- **Proper `q`-Coloring Endpoint (`t = 0`, `q ≥ 3`, `d ≥ 3`)**: from `StrictKS` at `β = 0` and
`PottsUniformOverlapExpHyp`, establishes all three consequences:
(a) **Lemma 4.21 at `t = 0`** (`eq:holomorphic-truncation` on a complex disk around `0`),
(b) **Theorem 5.1 pointwise zero-freeness at `β = 0`** (via shifted `TruncatedRSSCData` on
    `ball (r₁ / 8) (3 * r₁ / 4) ⊆ ball 0 r₁` with real interval `I = (0, r₁ / 4)`), and
(c) **Lemma 4.26 (`coloring_variational_rs_converse`)**: both `IsColorableWHP d q` and
    `IsReplicaSymmetric (pottsKernel d q) d 0`. -/
theorem coloring_truncation_zero_free_and_rs_of_uniform_overlap {d q : ℕ}
    (hd : 3 ≤ d) (hq : 3 ≤ q) (hKS : StrictKS (pottsKernel d q) d 0)
    (hov : PottsUniformOverlapExpHyp d q) :
    (∃ (B : Set (Fin q → Fin q → ℝ)) (r γ M_a : ℝ), 0 < r ∧ 0 < γ ∧ 0 < M_a ∧
      ∃ E : ∀ n : ℕ, Set (RegPairing d n), ∀ᶠ n : ℕ in admissibleFilter d,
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
                cmFirstMoment d n (pottsKernel d q) w‖) ∧
    (∃ r > 0, Tendsto (fun n ↦ (rrgMeasure d n).real
      {G : SimpleGraph (Fin n) | ∀ z ∈ Metric.closedBall (0 : ℂ) r, pottsPartitionFn G q z ≠ 0})
      (admissibleFilter d) (𝓝 1)) ∧
    (IsColorableWHP d q ∧ IsReplicaSymmetric (pottsKernel d q) d 0) := by
  obtain ⟨B, r_tr, γ, M_a, E, pkg, hr_tr, hr_tr_lt, hr_tr1, hγ, hM_a, _, htrunc⟩ :=
    coloring_truncation_on_box hd hq hKS hov zero_lt_one
  obtain ⟨r_B3, hr_B3, hπ_B3, hB3, hdelta_ne⟩ :=
    potts_cycleFactor_B3_and_ne_zero hd (by omega) le_rfl zero_le_one hKS
  let r₁ : ℝ := min r_tr r_B3
  have hr₁ : 0 < r₁ := lt_min hr_tr hr_B3
  have hr₁_tr : r₁ ≤ r_tr := min_le_left _ _
  have hr₁_B3 : r₁ ≤ r_B3 := min_le_right _ _
  have hr₁1 : r₁ ≤ 1 := hr₁_tr.trans hr_tr1
  let t_c : ℝ := r₁ / 8
  let r_c : ℝ := 3 * r₁ / 4
  have hr_c : 0 < r_c := by dsimp only [r_c]; positivity
  have hball_sub : Metric.ball (t_c : ℂ) r_c ⊆ Metric.ball (0 : ℂ) r₁ := fun z hz ↦ by
    rw [Metric.mem_ball, Complex.dist_eq, sub_zero]
    have h1 : ‖z - (t_c : ℂ)‖ < r_c := by simpa [Metric.mem_ball, Complex.dist_eq] using hz
    have htri : ‖z‖ ≤ ‖z - (t_c : ℂ)‖ + ‖(t_c : ℂ)‖ := by
      simpa [sub_add_cancel] using norm_add_le (z - (t_c : ℂ)) (t_c : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg (by dsimp only [t_c]; positivity)] at htri
    dsimp only [t_c, r_c] at h1 htri; linarith
  have hqR : (3 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq
  have hks0_ineq : ((d : ℝ) - 1) * (1 / ((q : ℝ) - 1)) ^ 2 < 1 := by
    simpa only [sub_zero, add_zero] using
      (strictKS_potts_iff d (by omega) le_rfl zero_le_one).mp hKS
  have hI_mem : t_c ∈ Set.Ioo (0 : ℝ) (r₁ / 4) := by dsimp only [t_c]; constructor <;> linarith
  have hI_sub : ∀ s ∈ Set.Ioo (0 : ℝ) (r₁ / 4), (s : ℂ) ∈ Metric.ball (t_c : ℂ) r_c := fun s hs ↦ by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_lt]
    dsimp only [t_c, r_c]; constructor <;> linarith [hs.1, hs.2]
  have hP_diff := rssc_potts_differentiableOn_P (d := d) (by omega)
    ((Metric.ball_subset_ball (hr₁_tr.trans hr_tr_lt.le)).trans pkg.hr₀_U₀)
  have hπ_ne : ∀ z ∈ Metric.ball (0 : ℂ) r₁, ∀ a : Fin q, (pottsKernel d q).π z a ≠ 0 :=
    fun z hz a ↦ hπ_B3 z (Metric.ball_subset_closedBall (Metric.ball_subset_ball hr₁_B3 hz)) a
  have hB3' : ∀ K ⊆ Metric.ball (0 : ℂ) r₁, IsCompact K →
      Summable (fun ℓ ↦ cyclePoissonMean d ℓ *
        compactSupNorm K (cycleFactorDelta (pottsKernel d q) ℓ) ^ 2) :=
    fun K hK ↦ hB3 K (hK.trans (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall hr₁_B3)))
  have hdelta_ne' : ∀ ℓ ≥ 3, ∀ z ∈ Metric.ball (0 : ℂ) r₁,
      1 + cycleFactorDelta (pottsKernel d q) ℓ z ≠ 0 :=
    fun ℓ hℓ z hz ↦ hdelta_ne ℓ hℓ z
      (Metric.ball_subset_closedBall (Metric.ball_subset_ball hr₁_B3 hz))
  have hreal_I : ∀ s ∈ Set.Ioo (0 : ℝ) (r₁ / 4), RealKernelAt (pottsKernel d q) d s := fun s hs ↦ by
    have hs0 : 0 < s := hs.1
    have hs1 : s < 1 := by linarith [hs.2]
    have hdenR : (0 : ℝ) < (q : ℝ) - 1 + s := by linarith
    have hKS_s : StrictKS (pottsKernel d q) d s := by
      rw [strictKS_potts_iff d (by omega) hs0.le hs1.le]
      have hfrac_le : (1 - s) / ((q : ℝ) - 1 + s) ≤ 1 / ((q : ℝ) - 1) := by
        rw [div_le_div_iff₀ hdenR (by linarith)]; nlinarith
      have hsq_le := pow_le_pow_left₀ (div_nonneg (by linarith) hdenR.le) hfrac_le 2
      have hd1_nn : (0 : ℝ) ≤ (d : ℝ) - 1 := by
        have : (3 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd; linarith
      exact (mul_le_mul_of_nonneg_left hsq_le hd1_nn).trans_lt hks0_ineq
    exact rssc_potts_real_kernel_data (by omega) hs0.le hs1.le hKS_s
  have htrunc₁ := rssc_hasTruncBounds_mono_radius hr₁_tr htrunc
  let hdata : TruncatedRSSCData (pottsKernel d q) d t_c :=
    rsscBuildTruncatedRSSCDataOfTruncation hd pkg (hr₁_tr.trans_lt hr_tr_lt) hr_c hball_sub
      isOpen_Ioo hI_mem hI_sub (rssc_pottsKernel_P_star d q) hP_diff hπ_ne hB3' hdelta_ne'
      hreal_I hγ hM_a htrunc₁
  have hr1_eq : hdata.r₁ = r_c :=
    rssc_build_truncatedRSSCData_r₁ hd pkg (hr₁_tr.trans_lt hr_tr_lt) hr_c hball_sub
      isOpen_Ioo hI_mem hI_sub (rssc_pottsKernel_P_star d q) hP_diff hπ_ne hB3' hdelta_ne'
      hreal_I hγ hM_a htrunc₁
  have hzf0 : ∃ r > 0, Tendsto (fun n ↦ (rrgMeasure d n).real
      {G : SimpleGraph (Fin n) | ∀ z ∈ Metric.closedBall (0 : ℂ) r, pottsPartitionFn G q z ≠ 0})
      (admissibleFilter d) (𝓝 1) := by
    have hcan := pointwise_zero_free_of_truncated_rssc hd hdata
    have hinter := tendsto_rrg_biInter_of_finset hd ({true, false} : Finset Bool)
      (A := fun b n ↦ if b then SimpleGraph.prescribedDegreeSet (fun _ : Fin n ↦ d)
        else {G : SimpleGraph (Fin n) |
          ∀ z ∈ Metric.closedBall (t_c : ℂ) (hdata.r₁ / 4),
            canonicalPartitionFn (pottsKernel d q) G z ≠ 0})
      (fun b _ ↦ by
        cases b
        · simpa using hcan
        · simpa using tendsto_rrg_prescribedDegreeSet_rssc hd)
    refine ⟨r₁ / 16, by positivity, tendsto_rrg_of_subset hd (fun n G hG z hz ↦ ?_) hinter⟩
    simp only [Set.mem_iInter, Finset.mem_insert, Finset.mem_singleton] at hG
    have hGdeg : G ∈ SimpleGraph.prescribedDegreeSet (fun _ : Fin n ↦ d) := by
      simpa using hG true (Or.inl rfl)
    have hGzf : ∀ w ∈ Metric.closedBall (t_c : ℂ) (hdata.r₁ / 4),
        canonicalPartitionFn (pottsKernel d q) G w ≠ 0 := by
      simpa using hG false (Or.inr rfl)
    have hz_norm : ‖z‖ ≤ r₁ / 16 := by simpa [Metric.mem_closedBall, Complex.dist_eq] using hz
    have hz_mem : z ∈ Metric.closedBall (t_c : ℂ) (hdata.r₁ / 4) := by
      rw [Metric.mem_closedBall, Complex.dist_eq]
      have htri : ‖z - (t_c : ℂ)‖ ≤ ‖z‖ + ‖(t_c : ℂ)‖ := norm_sub_le z (t_c : ℂ)
      rw [Complex.norm_real, Real.norm_of_nonneg (by dsimp only [t_c]; positivity)] at htri
      rw [hr1_eq]; dsimp only [t_c, r_c] at htri ⊢; linarith
    have hden_ne : (q : ℂ) - 1 + z ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.sub_re, Complex.natCast_re, Complex.one_re,
        Complex.zero_re] at hre
      have habs : |z.re| ≤ r₁ / 16 := (Complex.abs_re_le_norm z).trans hz_norm
      linarith [(abs_le.mp habs).1]
    rw [pottsPartitionFn_eq_canonical (by omega) hGdeg hden_ne]
    exact hGzf z hz_mem
  have hrs_col := coloring_rs_and_colorable_of_truncated_ssc hd hq fun ε hε ↦
    Classical.choice (coloring_truncatedRealSSCData_nonempty hd hq hKS hov hε)
  exact ⟨⟨B, r_tr, γ, M_a, hr_tr, hγ, hM_a, E, htrunc⟩, hzf0,
    (isColorableWHP_iff_pottsPartitionFn hd (by omega)).mpr hrs_col.1, hrs_col.2⟩

end ColoringEndpointRSSC

end Papers.arxiv_2610_40510
