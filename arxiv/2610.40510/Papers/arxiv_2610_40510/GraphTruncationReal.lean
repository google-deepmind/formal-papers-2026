module

/-
Source paper: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2 (2026), Appendix E.4 (Proof of Lemma 4.21, Steps 2 and 3).
-/

public import Papers.arxiv_2610_40510.VariationalRSConverse
public import Papers.arxiv_2610_40510.GraphTruncationCore

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Real Typical-Graph Truncation and Quantitative Potts Scaling (Lemma 4.21, Steps 2–3)

Formalization of Steps 2 and 3 of Appendix E.4 (Lemma 4.21, `lem:graph-truncation`) of Zejia Chen,
Chunyang Wang, and Xinyuan Zhang, *Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold* (arXiv:2610.40510v2).

## Main declarations

* `pairedLocalMeasure_profile_tail_of_quad_gap`: paired profile-tail bridge on `Ω × Ω` from
  `prop_profile_moments_part1` and a local quadratic gap on `B`, with constants depending only on
  `(d, |Ω|, c_*, γ_B)` (uniform in `x`).
* `quantitative_three_truncation_errors`: Step 2 of Appendix E.4 (Eq. `eq:three-truncation-errors`),
  combining `lemma_E1_profile_concentration` on `Ω × Ω` with `paley_zygmund_cutoff_mass` while
  tracking the explicit dependence on the edit-Lipschitz constant `L` and overlap rate `γ₀`.
* `quantitative_potts_truncation_exponent`: Step 3 quantitative scaling near `t = 0`, establishing
  the explicit exponent `c(x) ≥ c_2 * (1 + log (1 / x)) ^ (-6 : ℤ)` with `c_2 > 0` independent of
  `x ∈ (0, x_*]`.
-/

public section

open Complex Filter Matrix MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Finset

namespace Papers.arxiv_2610_40510

/-! ### 1. Paired Profile Tail Bridge on `Ω × Ω` -/

section PairedProfileTail

private lemma SafeBetheKernel.π_im_gtr {Ω : Type*} [Fintype Ω] {bk : BetheKernel Ω} {t : ℝ}
    (hk : SafeBetheKernel bk t) (a : Ω) : (bk.π (t : ℂ) a).im = 0 := by
  simp [BetheKernel.π, hk.P_real]

private lemma SafeBetheKernel.P_nonneg_gtr {Ω : Type*} [Fintype Ω] {bk : BetheKernel Ω} {t : ℝ}
    (hk : SafeBetheKernel bk t) (a b : Ω) : 0 ≤ (bk.P (t : ℂ) a b).re := by
  have hπ_ne : ∀ c : Ω, bk.π (t : ℂ) c ≠ 0 := fun c h0 =>
    (hk.π_pos c).ne' (by rw [h0, Complex.zero_re])
  have hP : bk.P (t : ℂ) a b = bk.M (t : ℂ) a b * (bk.π (t : ℂ) a * bk.π (t : ℂ) b) := by
    rw [BetheKernel.M, div_mul_cancel₀ _ (mul_ne_zero (hπ_ne a) (hπ_ne b))]
  have hM_im : (bk.M (t : ℂ) a b).im = 0 := by
    have hR : ∀ z : ℂ, z.im = 0 → z = (z.re : ℂ) := fun z hz => Complex.ext rfl hz
    rw [BetheKernel.M, hR _ (hk.P_real a b), hR _ (hk.π_im_gtr a), hR _ (hk.π_im_gtr b),
      ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_im]
  rw [hP, Complex.mul_re, Complex.mul_re, Complex.mul_im, hk.π_im_gtr a, hk.π_im_gtr b, hM_im]
  simp only [mul_zero, zero_mul, sub_zero, add_zero]
  exact mul_nonneg (hk.M_nonneg a b) (mul_nonneg (hk.π_nonneg a) (hk.π_nonneg b))

private lemma SafeBetheKernel.partialFirstMoment_pos_gtr {d n : ℕ} (heven : Even (d * n))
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

private lemma measureReal_finset_eq_sum_gtr {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (s : Finset α) :
    μ.real (s : Set α) = ∑ x ∈ s, μ.real {x} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.coe_insert, Set.insert_eq, measureReal_union
        (Set.disjoint_singleton_left.mpr (by simpa using ha))
        (Finset.finite_toSet t).measurableSet, Finset.sum_insert ha, ih]

private lemma cmMeasure_real_singleton_eq_zero_of_not_pairing {d n : ℕ} {g : RegPairing d n}
    (hg : ¬ SimpleGraph.IsPairing g) : (cmMeasure d n).real {g} = 0 := by
  rw [cmMeasure, SimpleGraph.configPairingMeasure_def, Measure.real,
    Finset.uniformOn_coe_finset_apply_singleton]
  simp [SimpleGraph.mem_pairingFinset, hg]

/-- **Paired profile-tail bridge on `Ω × Ω`** (Appendix E.4, Step 2–3):
from a local quadratic gap for `profileBetheRate` of the paired kernel `P(x) ⊗ P(x)` on the
overlap box `B` together with a lower bound `c_star ≤ 𝔼[𝒵_{G,B}^{(2)}(x, x)]`, `pairedLocalMeasure`
satisfies a sub-Gaussian profile tail around `pairedProfileCenter d bk x` with constants
`(C_prof, c_prof, A_prof)` depending ONLY on `(d, |Ω|, c_star, γ_B)` (uniform in `bk, x, B, n`). -/
theorem pairedLocalMeasure_profile_tail_of_quad_gap {d : ℕ} (hd : 1 ≤ d) {Ω : Type*}
    [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Nonempty Ω]
    {c_star γ_B : ℝ} (hc_star : 0 < c_star) (hγ_B : 0 < γ_B) :
    ∃ C_prof c_prof A_prof : ℝ, 0 < C_prof ∧ 0 < c_prof ∧ 0 ≤ A_prof ∧
      ∀ {bk : BetheKernel Ω} {x : ℝ} (_hk : SafeBetheKernel bk x) (B : Set (Ω → Ω → ℝ))
        {n : ℕ}, 1 ≤ n → Even (d * n) →
        c_star ≤ partialLocalSecondMomentMean d n bk B x →
        (∀ (ρ : Ω × Ω → ℝ) (Q : (Ω × Ω) → (Ω × Ω) → ℝ),
          IsEdgeMarginal ρ Q →
          (fun a b => ρ (a, b)) ∈ B →
          (∀ p q, (bk.P (x : ℂ) p.1 q.1).re * (bk.P (x : ℂ) p.2 q.2).re = 0 → Q p q = 0) →
          profileBetheRate d
            (fun p => (bk.π (x : ℂ) p.1).re * (bk.π (x : ℂ) p.2).re)
            (fun p q => (bk.P (x : ℂ) p.1 q.1).re * (bk.P (x : ℂ) p.2 q.2).re) ρ Q ≤
            -γ_B * ((∑ p : Ω × Ω,
                (ρ p - (bk.π (x : ℂ) p.1).re * (bk.π (x : ℂ) p.2).re) ^ 2) +
              ∑ p : Ω × Ω, ∑ q : Ω × Ω,
                (Q p q - (bk.P (x : ℂ) p.1 q.1).re * (bk.P (x : ℂ) p.2 q.2).re) ^ 2)) →
        ∀ r : ℝ, 0 < r →
          (pairedLocalMeasure d n bk B x).real
              {y | r < profileL1Dist (profileOf y.1 y.2) (pairedProfileCenter d bk x)} ≤
            C_prof * ((n : ℝ) + 1) ^ A_prof * Real.exp (-c_prof * (n : ℝ) * r ^ 2) := by
  let m : ℕ := Fintype.card (Ω × Ω)
  have hm_pos : 1 ≤ m := Fintype.card_pos
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  let C_st : ℝ := ((m : ℝ) + 1) + 2 * (m : ℝ) * Real.log (d : ℝ) + 4 * ((m : ℝ) + 1)
  have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hdR
  have hC_st_nn : 0 ≤ C_st := by dsimp only [C_st]; positivity
  let C_prof : ℝ := (d : ℝ) ^ (m * m) / c_star
  let c_prof : ℝ := γ_B / (2 * (d : ℝ) ^ 2 * (m : ℝ) ^ 2)
  let A_prof : ℝ := C_st + ((m + m * m : ℕ) : ℝ)
  refine ⟨C_prof, c_prof, A_prof, by positivity, by positivity, by positivity, ?_⟩
  intro bk x hk B n hn heven hS_ge hgap r hr
  classical
  have hS_pos : 0 < partialLocalSecondMomentMean d n bk B x := hc_star.trans_le hS_ge
  have hprob_qB := isProbabilityMeasure_pairedLocalMeasure heven hk hS_pos
  have hj : 2 * (d * n / 2) ≤ d * n := by rcases heven with ⟨k, hk'⟩; omega
  have hprob_cm : IsProbabilityMeasure (cmMeasure d n) := by
    rw [← cmPartialMeasure_max_eq_cmMeasure heven]; exact isProbabilityMeasure_cmPartialMeasure hj
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  let e : Ω × Ω ≃ Fin m := Fintype.equivFin (Ω × Ω)
  let π2 : Ω × Ω → ℝ := fun p => (bk.π (x : ℂ) p.1).re * (bk.π (x : ℂ) p.2).re
  let P2 : Ω × Ω → Ω × Ω → ℝ := fun p q =>
    (bk.P (x : ℂ) p.1 q.1).re * (bk.P (x : ℂ) p.2 q.2).re
  let π2' : Fin m → ℝ := fun i => π2 (e.symm i)
  let P2' : Fin m → Fin m → ℝ := fun i j => P2 (e.symm i) (e.symm j)
  let bk2 : BetheKernel (Fin m) :=
    { P := fun z i j => (pairedBetheKernel bk).P z (e.symm i) (e.symm j)
      P_symm := fun z i j => (pairedBetheKernel bk).P_symm z (e.symm i) (e.symm j)
      φ := (pairedBetheKernel bk).φ }
  have hP2_eq : ∀ i j : Fin m, bk2.P (x : ℂ) i j = (P2' i j : ℂ) := fun i j => by
    have hR : ∀ z : ℂ, z.im = 0 → z = (z.re : ℂ) := fun z hz => Complex.ext rfl hz
    have h1 := hR _ (hk.P_real (e.symm i).1 (e.symm j).1)
    have h2 := hR _ (hk.P_real (e.symm i).2 (e.symm j).2)
    change bk.P (x : ℂ) (e.symm i).1 (e.symm j).1 * bk.P (x : ℂ) (e.symm i).2 (e.symm j).2 = _
    rw [h1, h2, ← Complex.ofReal_mul]
  have hP2_nn : ∀ i j : Fin m, 0 ≤ P2' i j := fun i j =>
    mul_nonneg (hk.P_nonneg_gtr _ _) (hk.P_nonneg_gtr _ _)
  have hπ2_pos : ∀ i : Fin m, 0 < π2' i := fun i => mul_pos (hk.π_pos _) (hk.π_pos _)
  have hrow2 : ∀ i : Fin m, ∑ j : Fin m, P2' i j = π2' i := fun i => by
    dsimp only [P2', π2', P2, π2]
    rw [Equiv.sum_comp e.symm (fun q => (bk.P (x : ℂ) (e.symm i).1 q.1).re *
      (bk.P (x : ℂ) (e.symm i).2 q.2).re), Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Complex.re_sum]
    rfl
  have hbk2_π : ∀ i : Fin m, bk2.π (x : ℂ) i = (pairedBetheKernel bk).π (x : ℂ) (e.symm i) :=
    fun i => Equiv.sum_comp e.symm (fun q => (pairedBetheKernel bk).P (x : ℂ) (e.symm i) q)
  have hbk2_M : ∀ i j : Fin m,
      bk2.M (x : ℂ) i j = (pairedBetheKernel bk).M (x : ℂ) (e.symm i) (e.symm j) := fun i j => by
    simp only [BetheKernel.M, hbk2_π]; rfl
  have hwt_re : ∀ (g : RegPairing d n), SimpleGraph.IsPairing g → ∀ τ : Fin n → Ω × Ω,
      partialConfigWeight bk g x (Prod.fst ∘ τ) * partialConfigWeight bk g x (Prod.snd ∘ τ) =
        (normConfigWeightPairing bk2 g (x : ℂ) (e ∘ τ)).re := fun g hg τ => by
    have hP_im : ∀ p q : Ω × Ω, ((pairedBetheKernel bk).P (x : ℂ) p q).im = 0 := fun p q => by
      simp only [pairedBetheKernel, Complex.mul_im, hk.P_real, mul_zero, zero_mul, add_zero]
    rw [← partialConfigWeight_pairedBetheKernel_eq_mul hk g τ,
      partialConfigWeight_eq_normConfigWeightPairing_re (pairedBetheKernel bk) hg hP_im τ]
    congr 1
    simp only [normConfigWeightPairing, Function.comp_apply, hbk2_π, hbk2_M, Equiv.symm_apply_apply]
  -- Express profile properties on `Fin m` via `spinProfile (e ∘ τ) g`.
  let distFin (vCount : Fin m → ℕ) (E : Fin m → Fin m → ℕ) : ℝ :=
    (∑ i : Fin m, |profileVertexDensity n m vCount i - π2' i|) +
    (d : ℝ) * ∑ i : Fin m, ∑ j : Fin m, |profileEdgeDensity n d m E i j - P2' i j|
  let goodProf (p : (Fin m → ℕ) × (Fin m → Fin m → ℕ)) : Prop :=
    (fun a b => profileVertexDensity n m p.1 (e (a, b))) ∈ B ∧ r < distFin p.1 p.2
  have hprof_iff : ∀ (g : RegPairing d n), SimpleGraph.IsPairing g → ∀ τ : Fin n → Ω × Ω,
      (empiricalOverlap (Prod.fst ∘ τ) (Prod.snd ∘ τ) ∈ B ∧
        r < profileL1Dist (profileOf g τ) (pairedProfileCenter d bk x)) ↔
        goodProf (spinProfile (e ∘ τ) g) := fun g hg τ => by
    have hv_eq : ∀ p : Ω × Ω,
        (spinProfile (e ∘ τ) g).1 (e p) = (intProfileOf g τ).vCount p := fun p => by
      simp only [spinProfile, vertexSpinCount, intProfileOf, Function.comp_apply,
        e.injective.eq_iff]
    have he_eq : ∀ p q : Ω × Ω,
        (spinProfile (e ∘ τ) g).2 (e p) (e q) = (intProfileOf g τ).eCount p q := fun p q => by
      simp only [spinProfile, halfEdgeEdgeCount, intProfileOf, Function.comp_apply,
        e.injective.eq_iff]
      exact congrArg Finset.card (by ext h; simp [hg.apply_ne h])
    have hu0 : ∀ p : Ω × Ω, (intProfileOf g τ).uCount p = 0 := fun p => by
      simp only [intProfileOf, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro h _; exact fun h1 => hg.apply_ne h h1.1
    have hov : empiricalOverlap (Prod.fst ∘ τ) (Prod.snd ∘ τ) =
        fun a b => profileVertexDensity n m (spinProfile (e ∘ τ) g).1 (e (a, b)) := by
      ext a b
      have hcard : (∑ v : Fin n, if (Prod.fst ∘ τ) v = a ∧ (Prod.snd ∘ τ) v = b
            then (1 : ℝ) else 0) =
          (#(Finset.univ.filter fun v : Fin n => τ v = (a, b)) : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun v _ => by simp [Function.comp_apply, Prod.ext_iff]
      simp only [empiricalOverlap, hcard, profileVertexDensity, hv_eq, intProfileOf,
        Fintype.card_fin, one_div, inv_mul_eq_div]
    have hdist : profileL1Dist (profileOf g τ) (pairedProfileCenter d bk x) =
        distFin (spinProfile (e ∘ τ) g).1 (spinProfile (e ∘ τ) g).2 := by
      have h1 : (∑ p : Ω × Ω, |(profileOf g τ).ρ p - (pairedProfileCenter d bk x).ρ p|) =
          ∑ i : Fin m, |profileVertexDensity n m (spinProfile (e ∘ τ) g).1 i - π2' i| := by
        rw [← Equiv.sum_comp e (fun i =>
          |profileVertexDensity n m (spinProfile (e ∘ τ) g).1 i - π2' i|)]
        exact Finset.sum_congr rfl fun p _ => by
          simp [profileOf, profileOfInt, profileVertexDensity, hv_eq, pairedProfileCenter, π2', π2]
      have h2 : (∑ p : Ω × Ω, ∑ q : Ω × Ω,
            |(profileOf g τ).W p q - (pairedProfileCenter d bk x).W p q|) =
          (d : ℝ) * ∑ i : Fin m, ∑ j : Fin m,
            |profileEdgeDensity n d m (spinProfile (e ∘ τ) g).2 i j - P2' i j| := by
        rw [← Equiv.sum_comp e, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Equiv.sum_comp e, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [profileOf, profileOfInt, pairedProfileCenter, profileEdgeDensity, P2', P2,
          Equiv.symm_apply_apply, he_eq p q]
        rw [show ((intProfileOf g τ).eCount p q : ℝ) / (n : ℝ) =
            (d : ℝ) * (((intProfileOf g τ).eCount p q : ℝ) / ((d : ℝ) * (n : ℝ))) by
              field_simp [hd_pos.ne', hn_pos.ne'],
          ← mul_sub, abs_mul, abs_of_pos hd_pos]
      have h3 : (∑ p : Ω × Ω, |(profileOf g τ).u p - (pairedProfileCenter d bk x).u p|) = 0 :=
        Finset.sum_eq_zero fun p _ => by simp [profileOf, profileOfInt, hu0, pairedProfileCenter]
      simp only [profileL1Dist, distFin, h1, h2, h3, add_zero]
    rw [hov, hdist]
  -- Rewrite the `ℚ_B` probability as a sum of `expectedProfileContrib` over `goodProf` profiles.
  have hprob_eq : (pairedLocalMeasure d n bk B x).real
        {y | r < profileL1Dist (profileOf y.1 y.2) (pairedProfileCenter d bk x)} =
      (∑ p ∈ (feasibleProfilesFinset n d m).filter goodProf,
        (expectedProfileContrib d n m bk2 (x : ℂ) p.1 p.2).re) /
        partialLocalSecondMomentMean d n bk B x := by
    let Sset := Finset.univ.filter fun y : RegPairing d n × (Fin n → Ω × Ω) =>
      r < profileL1Dist (profileOf y.1 y.2) (pairedProfileCenter d bk x)
    have hcoe : {y : RegPairing d n × (Fin n → Ω × Ω) |
        r < profileL1Dist (profileOf y.1 y.2) (pairedProfileCenter d bk x)} = (Sset : Set _) := by
      ext y; simp [Sset]
    rw [hcoe, measureReal_finset_eq_sum_gtr, Finset.sum_filter, Fintype.sum_prod_type]
    have hinner : ∀ g : RegPairing d n,
        (∑ τ : Fin n → Ω × Ω,
          if r < profileL1Dist (profileOf g τ) (pairedProfileCenter d bk x) then
            (pairedLocalMeasure d n bk B x).real {(g, τ)}
          else 0) =
        ((cmMeasure d n).real {g} *
          ∑ p ∈ (feasibleProfilesFinset n d m).filter goodProf,
            ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Fin m => spinProfile σ g = p),
              (normConfigWeightPairing bk2 g (x : ℂ) σ).re) /
          partialLocalSecondMomentMean d n bk B x := fun g => by
      by_cases hg : SimpleGraph.IsPairing g
      · simp_rw [pairedLocalMeasure_real_singleton hk hS_pos]
        have hstep1 : (∑ τ : Fin n → Ω × Ω,
              if r < profileL1Dist (profileOf g τ) (pairedProfileCenter d bk x) then
                (if empiricalOverlap (Prod.fst ∘ τ) (Prod.snd ∘ τ) ∈ B then
                  (cmMeasure d n).real {g} *
                    (partialConfigWeight bk g x (Prod.fst ∘ τ) *
                      partialConfigWeight bk g x (Prod.snd ∘ τ)) /
                    partialLocalSecondMomentMean d n bk B x
                else 0)
              else 0) =
            ((cmMeasure d n).real {g} *
              ∑ τ : Fin n → Ω × Ω,
                if goodProf (spinProfile (e ∘ τ) g) then
                  (normConfigWeightPairing bk2 g (x : ℂ) (e ∘ τ)).re
                else 0) / partialLocalSecondMomentMean d n bk B x := by
          rw [Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun τ _ => ?_
          have hiff := hprof_iff g hg τ
          rw [hwt_re g hg τ]
          by_cases h1 : r < profileL1Dist (profileOf g τ) (pairedProfileCenter d bk x) <;>
            by_cases h2 : empiricalOverlap (Prod.fst ∘ τ) (Prod.snd ∘ τ) ∈ B
          · have hgp : goodProf (spinProfile (e ∘ τ) g) := hiff.mp ⟨h2, h1⟩
            simp [h1, h2, hgp]
          · have hgp : ¬ goodProf (spinProfile (e ∘ τ) g) := fun h => h2 (hiff.mpr h).1
            simp [h1, h2, hgp]
          · have hgp : ¬ goodProf (spinProfile (e ∘ τ) g) := fun h => h1 (hiff.mpr h).2
            simp [h1, hgp]
          · have hgp : ¬ goodProf (spinProfile (e ∘ τ) g) := fun h => h1 (hiff.mpr h).2
            simp [h1, hgp]
        rw [hstep1]
        congr 2
        let eτ : (Fin n → Ω × Ω) ≃ (Fin n → Fin m) := Equiv.arrowCongr (Equiv.refl (Fin n)) e
        refine (Fintype.sum_equiv eτ
          (fun τ => if goodProf (spinProfile (e ∘ τ) g) then
            (normConfigWeightPairing bk2 g (x : ℂ) (e ∘ τ)).re else 0)
          (fun σ => if goodProf (spinProfile σ g) then
            (normConfigWeightPairing bk2 g (x : ℂ) σ).re else 0)
          (fun _ => rfl)).trans ?_
        rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
          (t := feasibleProfilesFinset n d m) (g := fun σ : Fin n → Fin m => spinProfile σ g)
          (fun σ _ => spinProfile_mem_feasibleProfilesFinset σ hg),
          Finset.sum_filter (s := feasibleProfilesFinset n d m) (p := goodProf)]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hp : goodProf p
        · simp only [hp, ↓reduceIte]
          refine Finset.sum_congr rfl fun σ hσ => ?_
          simp only [(Finset.mem_filter.mp hσ).2, hp, ↓reduceIte]
        · simp only [hp, ↓reduceIte]
          exact Finset.sum_eq_zero fun σ hσ => by
            simp only [(Finset.mem_filter.mp hσ).2, hp, ↓reduceIte]
      · have h0 := cmMeasure_real_singleton_eq_zero_of_not_pairing hg
        simp_rw [pairedLocalMeasure_real_singleton hk hS_pos, h0, zero_mul, zero_div, ite_self,
          Finset.sum_const_zero]
    simp_rw [hinner, ← Finset.sum_div]
    congr 1
    have hmul_in : (∑ g : RegPairing d n, (cmMeasure d n).real {g} *
          ∑ p ∈ (feasibleProfilesFinset n d m).filter goodProf,
            ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Fin m => spinProfile σ g = p),
              (normConfigWeightPairing bk2 g (x : ℂ) σ).re) =
        ∑ g : RegPairing d n, ∑ p ∈ (feasibleProfilesFinset n d m).filter goodProf,
          (cmMeasure d n).real {g} *
            ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Fin m => spinProfile σ g = p),
              (normConfigWeightPairing bk2 g (x : ℂ) σ).re :=
      Finset.sum_congr rfl fun g _ => Finset.mul_sum _ _ _
    rw [hmul_in, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [expectedProfileContrib, integral_fintype Integrable.of_finite, Complex.re_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.re_sum]
  -- Bound each `goodProf` profile term via `prop_profile_moments_part1` + `hgap`.
  have hterm_le : ∀ p ∈ (feasibleProfilesFinset n d m).filter goodProf,
      (expectedProfileContrib d n m bk2 (x : ℂ) p.1 p.2).re ≤
        ((n : ℝ) + 1) ^ C_st * Real.exp (-c_prof * (n : ℝ) * r ^ 2) := fun p hp => by
    have hfeas : IsFeasibleProfile n d m p.1 p.2 :=
      mem_feasibleProfilesFinset.mp (Finset.mem_filter.mp hp).1
    have hgood : goodProf p := (Finset.mem_filter.mp hp).2
    have hpm := prop_profile_moments_part1 hd hn heven hP2_eq hP2_nn hπ2_pos hrow2 hfeas
    let ρ' := profileVertexDensity n m p.1
    let Q' := profileEdgeDensity n d m p.2
    by_cases hbot : profileBetheRateEReal d π2' P2' ρ' Q' = ⊥
    · have h0 := hpm.2.2.1 hbot
      rw [h0, Complex.zero_re]; positivity
    · have hle := hpm.2.2.2 hbot
      have hsupp' : ∀ i j : Fin m, P2' i j = 0 → Q' i j = 0 := by
        by_contra hnot
        exact hbot (by rw [profileBetheRateEReal, ite_eq_right hnot])
      let ρΩ : Ω × Ω → ℝ := fun q => ρ' (e q)
      let QΩ : (Ω × Ω) → (Ω × Ω) → ℝ := fun q₁ q₂ => Q' (e q₁) (e q₂)
      have hmarg' := isEdgeMarginal_of_isFeasibleProfile hd hn hfeas
      have hmargΩ : IsEdgeMarginal ρΩ QΩ :=
        ⟨fun q => hmarg'.1 (e q),
          by rw [Equiv.sum_comp e]; exact hmarg'.2.1,
          fun q₁ q₂ => hmarg'.2.2.1 (e q₁) (e q₂),
          fun q₁ q₂ => hmarg'.2.2.2.1 (e q₁) (e q₂),
          fun q₁ => by rw [Equiv.sum_comp e (fun j => Q' (e q₁) j)]; exact hmarg'.2.2.2.2 (e q₁)⟩
      have hsuppΩ : ∀ q₁ q₂, P2 q₁ q₂ = 0 → QΩ q₁ q₂ = 0 := fun q₁ q₂ h0 =>
        hsupp' (e q₁) (e q₂) (by simpa [P2'] using h0)
      have hrate_eq : profileBetheRate d π2' P2' ρ' Q' = profileBetheRate d π2 P2 ρΩ QΩ := by
        simp only [profileBetheRate, finKLDivergence]
        have hkl1 : (∑ q : Ω × Ω, ρΩ q * Real.log (ρΩ q / π2 q)) =
            ∑ i : Fin m, ρ' i * Real.log (ρ' i / π2' i) := by
          rw [← Equiv.sum_comp e (fun i => ρ' i * Real.log (ρ' i / π2' i))]
          exact Finset.sum_congr rfl fun q _ => by simp [ρΩ, π2']
        have hkl2 : (∑ q : (Ω × Ω) × (Ω × Ω), Function.uncurry QΩ q *
              Real.log (Function.uncurry QΩ q / Function.uncurry P2 q)) =
            ∑ ij : Fin m × Fin m, Function.uncurry Q' ij *
              Real.log (Function.uncurry Q' ij / Function.uncurry P2' ij) := by
          rw [← Equiv.sum_comp (Equiv.prodCongr e e)]
          exact Finset.sum_congr rfl fun q _ => by simp [QΩ, P2', Function.uncurry]
        rw [hkl1, hkl2]
      have hgap_p := hgap ρΩ QΩ hmargΩ hgood.1 hsuppΩ
      -- Cauchy–Schwarz: `r^2 < distFin^2 ≤ (2 d^2 m^2) * (‖ρ - π2‖₂² + ‖Q - P2‖_F²)`.
      have hcs1 : (∑ i : Fin m, |ρ' i - π2' i|) ^ 2 ≤
          (m : ℝ) * ∑ i : Fin m, (ρ' i - π2' i) ^ 2 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
          (fun _ => (1 : ℝ)) (fun i => |ρ' i - π2' i|)
        simpa [sq_abs] using h
      have hcs2 : (∑ i : Fin m, ∑ j : Fin m, |Q' i j - P2' i j|) ^ 2 ≤
          (m : ℝ) ^ 2 * ∑ i : Fin m, ∑ j : Fin m, (Q' i j - P2' i j) ^ 2 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m × Fin m))
          (fun _ => (1 : ℝ)) (fun ij => |Q' ij.1 ij.2 - P2' ij.1 ij.2|)
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, nsmul_eq_mul, mul_one, ← sq, Nat.cast_pow, sq_abs,
          Fintype.sum_prod_type] at h
        exact h
      have hsum_eq1 : (∑ q : Ω × Ω, (ρΩ q - π2 q) ^ 2) = ∑ i : Fin m, (ρ' i - π2' i) ^ 2 := by
        rw [← Equiv.sum_comp e (fun i => (ρ' i - π2' i) ^ 2)]
        exact Finset.sum_congr rfl fun q _ => by simp [ρΩ, π2']
      have hsum_eq2 : (∑ q₁ : Ω × Ω, ∑ q₂ : Ω × Ω, (QΩ q₁ q₂ - P2 q₁ q₂) ^ 2) =
          ∑ i : Fin m, ∑ j : Fin m, (Q' i j - P2' i j) ^ 2 := by
        rw [← Equiv.sum_comp e]
        exact Finset.sum_congr rfl fun q₁ _ => by
          rw [← Equiv.sum_comp e]
          exact Finset.sum_congr rfl fun q₂ _ => by simp [QΩ, P2']
      have hdist_sq : r ^ 2 ≤ 2 * (d : ℝ) ^ 2 * (m : ℝ) ^ 2 *
          ((∑ q : Ω × Ω, (ρΩ q - π2 q) ^ 2) +
            ∑ q₁ : Ω × Ω, ∑ q₂ : Ω × Ω, (QΩ q₁ q₂ - P2 q₁ q₂) ^ 2) := by
        let A1 := ∑ i : Fin m, |ρ' i - π2' i|
        let B1 := ∑ i : Fin m, ∑ j : Fin m, |Q' i j - P2' i j|
        have hlt : r ^ 2 ≤ (A1 + (d : ℝ) * B1) ^ 2 :=
          pow_le_pow_left₀ hr.le hgood.2.le 2
        have hab : (A1 + (d : ℝ) * B1) ^ 2 ≤ 2 * A1 ^ 2 + 2 * (d : ℝ) ^ 2 * B1 ^ 2 := by
          nlinarith [sq_nonneg (A1 - (d : ℝ) * B1)]
        have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
        have hm2 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
        have hdm : (m : ℝ) ≤ (d : ℝ) ^ 2 * (m : ℝ) ^ 2 := by nlinarith
        have h1nn : 0 ≤ ∑ i : Fin m, (ρ' i - π2' i) ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        have h2nn : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, (Q' i j - P2' i j) ^ 2 :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        rw [hsum_eq1, hsum_eq2]
        nlinarith [mul_le_mul_of_nonneg_right hdm h1nn,
          mul_le_mul_of_nonneg_left hcs2 (by positivity)]
      have hrate_le : profileBetheRate d π2' P2' ρ' Q' ≤ -c_prof * r ^ 2 := by
        rw [hrate_eq]
        have hdiv : r ^ 2 / (2 * (d : ℝ) ^ 2 * (m : ℝ) ^ 2) ≤
            (∑ q : Ω × Ω, (ρΩ q - π2 q) ^ 2) +
              ∑ q₁ : Ω × Ω, ∑ q₂ : Ω × Ω, (QΩ q₁ q₂ - P2 q₁ q₂) ^ 2 :=
          (div_le_iff₀ (by positivity)).mpr (by linarith)
        have hmul := mul_le_mul_of_nonneg_left hdiv hγ_B.le
        have hcp : c_prof * r ^ 2 = γ_B * (r ^ 2 / (2 * (d : ℝ) ^ 2 * (m : ℝ) ^ 2)) := by
          dsimp only [c_prof]; ring
        linarith
      calc (expectedProfileContrib d n m bk2 (x : ℂ) p.1 p.2).re
          ≤ Real.exp ((n : ℝ) * profileBetheRate d π2' P2' ρ' Q' + C_st * Real.log ((n : ℝ) + 1)) :=
              hle
        _ ≤ Real.exp (-c_prof * (n : ℝ) * r ^ 2 + C_st * Real.log ((n : ℝ) + 1)) :=
              Real.exp_le_exp.mpr (by nlinarith)
        _ = ((n : ℝ) + 1) ^ C_st * Real.exp (-c_prof * (n : ℝ) * r ^ 2) := by
              rw [add_comm, Real.exp_add, Real.rpow_def_of_pos (by positivity), mul_comm C_st]
  -- Sum over all `goodProf` feasible profiles and divide by `S_n ≥ c_star`.
  have hsum_le : (∑ p ∈ (feasibleProfilesFinset n d m).filter goodProf,
        (expectedProfileContrib d n m bk2 (x : ℂ) p.1 p.2).re) ≤
      (d : ℝ) ^ (m * m) * ((n : ℝ) + 1) ^ A_prof * Real.exp (-c_prof * (n : ℝ) * r ^ 2) := by
    have hcard_le : (#((feasibleProfilesFinset n d m).filter goodProf) : ℝ) ≤
        (d : ℝ) ^ (m * m) * ((n : ℝ) + 1) ^ (m + m * m) :=
      (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans (card_feasibleProfilesFinset_le n d m hd)
    calc ∑ p ∈ (feasibleProfilesFinset n d m).filter goodProf,
            (expectedProfileContrib d n m bk2 (x : ℂ) p.1 p.2).re
        ≤ ∑ _p ∈ (feasibleProfilesFinset n d m).filter goodProf,
            ((n : ℝ) + 1) ^ C_st * Real.exp (-c_prof * (n : ℝ) * r ^ 2) :=
          Finset.sum_le_sum hterm_le
      _ = (#((feasibleProfilesFinset n d m).filter goodProf) : ℝ) *
            (((n : ℝ) + 1) ^ C_st * Real.exp (-c_prof * (n : ℝ) * r ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((d : ℝ) ^ (m * m) * ((n : ℝ) + 1) ^ (m + m * m)) *
            (((n : ℝ) + 1) ^ C_st * Real.exp (-c_prof * (n : ℝ) * r ^ 2)) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (d : ℝ) ^ (m * m) * ((n : ℝ) + 1) ^ A_prof * Real.exp (-c_prof * (n : ℝ) * r ^ 2) := by
          rw [show ((n : ℝ) + 1) ^ (m + m * m) = ((n : ℝ) + 1) ^ ((m + m * m : ℕ) : ℝ) from
                (Real.rpow_natCast _ _).symm,
            show (d : ℝ) ^ (m * m) * ((n : ℝ) + 1) ^ ((m + m * m : ℕ) : ℝ) *
                (((n : ℝ) + 1) ^ C_st * Real.exp (-c_prof * (n : ℝ) * r ^ 2)) =
              (d : ℝ) ^ (m * m) * (((n : ℝ) + 1) ^ C_st * ((n : ℝ) + 1) ^ ((m + m * m : ℕ) : ℝ)) *
                Real.exp (-c_prof * (n : ℝ) * r ^ 2) by ring,
            ← Real.rpow_add (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  rw [hprob_eq]
  calc (∑ p ∈ (feasibleProfilesFinset n d m).filter goodProf,
          (expectedProfileContrib d n m bk2 (x : ℂ) p.1 p.2).re) /
          partialLocalSecondMomentMean d n bk B x
      ≤ ((d : ℝ) ^ (m * m) * ((n : ℝ) + 1) ^ A_prof * Real.exp (-c_prof * (n : ℝ) * r ^ 2)) /
          c_star :=
        div_le_div₀ (by positivity) hsum_le hc_star hS_ge
    _ = C_prof * ((n : ℝ) + 1) ^ A_prof * Real.exp (-c_prof * (n : ℝ) * r ^ 2) := by
        dsimp only [C_prof]; ring

end PairedProfileTail

/-! ### 2. Step 2 Quantitative Partition-Function Cutoff and Step 3 Potts Scaling -/

section QuantitativeTruncation

private lemma planted_nonB_overlap_eq_cm_ratio {d n : ℕ} (heven : Even (d * n))
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {bk : BetheKernel Ω} {x : ℝ} (hk : SafeBetheKernel bk x) (B : Set (Ω → Ω → ℝ)) :
    open scoped Classical in
    (∫ y, (∑ τ : Fin n → Ω,
      if empiricalOverlap y.2 τ ∉ B then partialGibbsProb bk y.1 x τ else 0)
      ∂plantedMeasure d n bk x) =
      (∫ g, ((partialPartitionFn bk g x) ^ 2 - partialLocalSecondMoment bk B g x) /
        partialPartitionFn bk g x ∂cmMeasure d n) /
        partialFirstMoment d n (d * n / 2) bk x := by
  classical
  have hj : 2 * (d * n / 2) ≤ d * n := by rcases heven with ⟨k, hk'⟩; omega
  have hcm_eq : cmPartialMeasure d n (d * n / 2) = cmMeasure d n :=
    cmPartialMeasure_max_eq_cmMeasure heven
  have hprob_cm : IsProbabilityMeasure (cmMeasure d n) := by
    rw [← hcm_eq]; exact isProbabilityMeasure_cmPartialMeasure hj
  have ha_pos : 0 < partialFirstMoment d n (d * n / 2) bk x := hk.partialFirstMoment_pos_gtr heven
  have hprob_q : IsProbabilityMeasure (plantedMeasure d n bk x) :=
    isProbabilityMeasure_plantedPartialMeasure hk.π_nonneg hk.M_nonneg ha_pos
  rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type,
    integral_fintype Integrable.of_finite, Finset.sum_div]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hZ_ne : partialPartitionFn bk g x ≠ 0 := (hk.partialPartitionFn_pos g).ne'
  simp_rw [smul_eq_mul, plantedMeasure,
    plantedPartialMeasure_real_singleton hk.π_nonneg hk.M_nonneg ha_pos, hcm_eq]
  have hcompl : (∑ σ : Fin n → Ω, ∑ τ : Fin n → Ω,
        if empiricalOverlap σ τ ∉ B then
          partialConfigWeight bk g x σ * partialConfigWeight bk g x τ
        else 0) =
      (partialPartitionFn bk g x) ^ 2 - partialLocalSecondMoment bk B g x := by
    have hsq : (partialPartitionFn bk g x) ^ 2 =
        ∑ p : (Fin n → Ω) × (Fin n → Ω),
          partialConfigWeight bk g x p.1 * partialConfigWeight bk g x p.2 := by
      rw [sq, partialPartitionFn, Finset.sum_mul_sum, Fintype.sum_prod_type]
    rw [hsq, partialLocalSecondMoment, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun p : (Fin n → Ω) × (Fin n → Ω) => empiricalOverlap p.1 p.2 ∈ B)]
    have hcomp : ∑ p ∈ Finset.univ.filter (fun p : (Fin n → Ω) × (Fin n → Ω) =>
          ¬ empiricalOverlap p.1 p.2 ∈ B),
          partialConfigWeight bk g x p.1 * partialConfigWeight bk g x p.2 =
        ∑ σ : Fin n → Ω, ∑ τ : Fin n → Ω,
          if empiricalOverlap σ τ ∉ B then
            partialConfigWeight bk g x σ * partialConfigWeight bk g x τ
          else 0 := by rw [Finset.sum_filter, Fintype.sum_prod_type]
    linarith
  have hlhs : (∑ σ : Fin n → Ω, (cmMeasure d n).real {g} * partialConfigWeight bk g x σ /
        partialFirstMoment d n (d * n / 2) bk x *
        ∑ τ : Fin n → Ω, if empiricalOverlap σ τ ∉ B then
          partialGibbsProb bk g x τ else 0) =
      (cmMeasure d n).real {g} /
        (partialFirstMoment d n (d * n / 2) bk x * partialPartitionFn bk g x) *
        ∑ σ : Fin n → Ω, ∑ τ : Fin n → Ω,
          if empiricalOverlap σ τ ∉ B then
            partialConfigWeight bk g x σ * partialConfigWeight bk g x τ
          else 0 := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    simp only [partialGibbsProb, hZ_ne, ↓reduceIte]
    split_ifs <;> ring
  rw [hlhs, hcompl]; field_simp [ha_pos.ne', hZ_ne]

private lemma eventually_log_add_one_le_mul (K δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, K * Real.log ((n : ℝ) + 1) ≤ δ * (n : ℝ) := by
  have hlim : Tendsto (fun n : ℕ => K * Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
    have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h1 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      hlog.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun n : ℕ => (1 : ℝ) + (1 : ℝ) / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [add_zero] at hinv
      refine hinv.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0]
    have hprod := (h1.mul h2).const_mul K
    rw [mul_one, mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hn1]
  filter_upwards [(Metric.tendsto_nhds.mp hlim) δ hδ, eventually_ge_atTop 1] with n hn hge
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.dist_eq, sub_zero] at hn
  have hlt : K * Real.log ((n : ℝ) + 1) / (n : ℝ) < δ := (abs_lt.mp hn).2
  exact (div_le_iff₀ hn_pos).mp hlt.le

/-- **Step 2 of Appendix E.4 (Eq. `eq:three-truncation-errors`, quantitative)**:
given profile-tail constants `(C_prof, c_prof, A_prof)` and upper second-moment ratio `C_star`,
there exists `c_conc > 0` depending ONLY on `(d, |Ω|, C_prof, c_prof, A_prof)` such that for any
`bk, x, B, L > 0, γ₀ > 0` satisfying `L`-edge-Lipschitz regularity, `C_n ≤ C_star`, planted
overlap decay `η_n ≤ exp(-2 γ₀ n)`, and the paired profile tail, the partition-function cutoff
`E_n = {g | 𝒵_g(x) ≤ a_n(x) exp((γ₀ / 2) n)}` satisfies Eq. `eq:three-truncation-errors` with
explicit exponent `c_exp = (1 / 2) * min (γ₀ / 2) (min (3 γ₀ / 2) (c_conc * (γ₀ / 2)^2 / L^2))`. -/
theorem quantitative_three_truncation_errors {d : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {C_prof c_prof A_prof C_star : ℝ} (hC_prof : 0 < C_prof) (hc_prof : 0 < c_prof)
    (hA_prof : 0 ≤ A_prof) (hC_star : 0 < C_star) :
    ∃ c_conc : ℝ, 0 < c_conc ∧
      ∀ {bk : BetheKernel Ω} {x : ℝ} (_hk : SafeBetheKernel bk x)
        (B : Set (Ω → Ω → ℝ)) {L γ₀ : ℝ}, 0 < L → 0 < γ₀ →
        (∀ n : ℕ, ∀ g g' : RegPairing d n, IsPartialPairing g → IsPartialPairing g' →
          |Real.log (partialPartitionFn bk g x) - Real.log (partialPartitionFn bk g' x)| ≤
            L * (edgeSymDiff g g' : ℝ)) →
        (∀ᶠ n : ℕ in admissibleFilter d,
          0 < partialLocalSecondMomentMean d n bk B x ∧
          partialLocalSecondMomentMean d n bk B x /
            (partialFirstMoment d n (d * n / 2) bk x) ^ 2 ≤ C_star ∧
          (open scoped Classical in
            ∫ y, (∑ τ : Fin n → Ω,
              if empiricalOverlap y.2 τ ∉ B then partialGibbsProb bk y.1 x τ else 0)
              ∂plantedMeasure d n bk x) ≤ Real.exp (-2 * γ₀ * (n : ℝ)) ∧
          (∀ r : ℝ, 0 < r →
            (pairedLocalMeasure d n bk B x).real
              {y | r < profileL1Dist (profileOf y.1 y.2) (pairedProfileCenter d bk x)} ≤
              C_prof * ((n : ℝ) + 1) ^ A_prof * Real.exp (-c_prof * (n : ℝ) * r ^ 2))) →
        let ε : ℝ := γ₀ / 2
        let c_exp : ℝ := (1 / 2) * min ε (min (2 * γ₀ - ε) (c_conc * ε ^ 2 / L ^ 2))
        0 < c_exp ∧
        ∀ᶠ n : ℕ in admissibleFilter d,
          let a := partialFirstMoment d n (d * n / 2) bk x
          let E : Set (RegPairing d n) :=
            {g | partialPartitionFn bk g x ≤ a * Real.exp (ε * (n : ℝ))}
          open scoped Classical in
          (∫ g, (if g ∈ Eᶜ then partialPartitionFn bk g x else 0) ∂cmMeasure d n) / a +
          (∫ g, (if g ∈ Eᶜ then partialLocalSecondMoment bk B g x else 0) ∂cmMeasure d n) / a ^ 2 +
          (∫ g, (if g ∈ E then (partialPartitionFn bk g x) ^ 2 -
            partialLocalSecondMoment bk B g x else 0) ∂cmMeasure d n) / a ^ 2 ≤
            Real.exp (-c_exp * (n : ℝ)) := by
  obtain ⟨C', c', K, V, hC', hc', hK, _, hE1⟩ :=
    lemma_E1_profile_concentration (d := d) (Ω := Ω × Ω) hC_prof hc_prof hA_prof
  refine ⟨c' / 4, by positivity, ?_⟩
  intro bk x hk B L γ₀ hL hγ₀ hlip hev
  classical
  let ε : ℝ := γ₀ / 2
  have hε : 0 < ε := by positivity
  let c_rate : ℝ := min ε (min (2 * γ₀ - ε) ((c' / 4) * ε ^ 2 / L ^ 2))
  have hc_rate : 0 < c_rate := by
    refine lt_min hε (lt_min ?_ (by positivity))
    dsimp only [ε]; linarith
  have hc_exp : 0 < (1 / 2) * c_rate := by positivity
  refine ⟨hc_exp, ?_⟩
  have hadm_ev : ∀ᶠ n : ℕ in admissibleFilter d, AdmissibleN d n :=
    Filter.mem_inf_of_right (Filter.mem_principal_self _)
  have hη_half : ∀ᶠ n : ℕ in atTop, Real.exp (-2 * γ₀ * (n : ℝ)) ≤ 1 / 2 := by
    have hlim : Tendsto (fun n : ℕ => Real.exp (-2 * γ₀ * (n : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp <| by
        simpa [neg_mul] using Filter.Tendsto.const_mul_atTop_of_neg (by linarith : -(2 * γ₀) < 0)
          tendsto_natCast_atTop_atTop
    filter_upwards [(Metric.tendsto_nhds.mp hlim) (1 / 2) (by norm_num)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos _)] at hn
    exact hn.le
  have hK_ev : ∀ᶠ n : ℕ in atTop,
      K * Real.log ((n : ℝ) + 1) ≤ (n : ℝ) * (ε / 4) ^ 2 / L ^ 2 := by
    filter_upwards [eventually_log_add_one_le_mul K ((ε / 4) ^ 2 / L ^ 2) (by positivity)] with n hn
    have : ((ε / 4) ^ 2 / L ^ 2) * (n : ℝ) = (n : ℝ) * (ε / 4) ^ 2 / L ^ 2 := by ring
    linarith
  have htail_small : ∀ᶠ n : ℕ in atTop,
      C' * Real.exp (-c' * ((n : ℝ) * (ε / 4) ^ 2 / L ^ 2)) < 1 / (16 * C_star) := by
    have hrate : 0 < c' * (ε / 4) ^ 2 / L ^ 2 := by positivity
    have hlim : Tendsto (fun n : ℕ =>
        C' * Real.exp (-c' * ((n : ℝ) * (ε / 4) ^ 2 / L ^ 2))) atTop (𝓝 0) := by
      have hexp0 : Tendsto (fun n : ℕ => Real.exp (-(c' * (ε / 4) ^ 2 / L ^ 2) * (n : ℝ)))
          atTop (𝓝 0) := Real.tendsto_exp_atBot.comp <| by
        simpa [neg_mul] using Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hrate)
          tendsto_natCast_atTop_atTop
      have := hexp0.const_mul C'
      rw [mul_zero] at this
      exact this.congr fun n => by congr 2; ring
    filter_upwards [(Metric.tendsto_nhds.mp hlim) (1 / (16 * C_star)) (by positivity)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hn
    exact hn
  have hlogM_ev : ∀ᶠ n : ℕ in atTop, Real.log (4 * C_star) ≤ (ε / 4) * (n : ℝ) := by
    have hlim : Tendsto (fun n : ℕ => (ε / 4) * (n : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
    exact hlim.eventually (Filter.eventually_ge_atTop (Real.log (4 * C_star)))
  have hpref_ev : ∀ᶠ n : ℕ in atTop,
      Real.log (2 + C_star + C_star * C') ≤ (c_rate / 2) * (n : ℝ) := by
    have hlim : Tendsto (fun n : ℕ => (c_rate / 2) * (n : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
    exact hlim.eventually (Filter.eventually_ge_atTop (Real.log (2 + C_star + C_star * C')))
  filter_upwards [hev, hadm_ev, Filter.mem_inf_of_left hη_half, Filter.mem_inf_of_left hK_ev,
    Filter.mem_inf_of_left htail_small, Filter.mem_inf_of_left hlogM_ev,
    Filter.mem_inf_of_left hpref_ev] with n ⟨hS_pos, hCn_le, hη_le, hprof_tail⟩
      hadm hη_h hK_n hts hlogM hpref
  have heven : Even (d * n) := hadm.2.2
  have hj : 2 * (d * n / 2) ≤ d * n := by rcases heven with ⟨k, hk'⟩; omega
  have hcm_eq : cmPartialMeasure d n (d * n / 2) = cmMeasure d n :=
    cmPartialMeasure_max_eq_cmMeasure heven
  have hprob_cm : IsProbabilityMeasure (cmMeasure d n) := by
    rw [← hcm_eq]; exact isProbabilityMeasure_cmPartialMeasure hj
  let a := partialFirstMoment d n (d * n / 2) bk x
  have ha_pos : 0 < a := hk.partialFirstMoment_pos_gtr heven
  let S := partialLocalSecondMomentMean d n bk B x
  let μ := pairedLocalMeasure d n bk B x
  have hprob_μ : IsProbabilityMeasure μ := isProbabilityMeasure_pairedLocalMeasure heven hk hS_pos
  let ν : Fin n → Measure Bool := fun _ => Measure.dirac false
  have hprob_ν : ∀ v : Fin n, IsProbabilityMeasure (ν v) := fun _ => inferInstance
  let f : RegPairing d n → ℝ := fun g => Real.log (partialPartitionFn bk g x / a)
  let H : RegPairing d n × (Fin n → Ω × Ω) × (Fin n → Bool) → ℝ := fun z => f z.1
  have hLipH : IsEditLipschitz {z | 0 < μ.real {(z.1, z.2.1)} ∧
      ∀ v, 0 < (ν v).real {z.2.2 v}} L H :=
    isEditLipschitz_graph_lift hL.le fun z hz z' hz' => by
      have h1 := pairedLocalMeasure_supp_isPartialPairing hk hS_pos (z.1, z.2.1) hz.1
      have h2 := pairedLocalMeasure_supp_isPartialPairing hk hS_pos (z'.1, z'.2.1) hz'.1
      have hsub : f z.1 - f z'.1 =
          Real.log (partialPartitionFn bk z.1 x) - Real.log (partialPartitionFn bk z'.1 x) := by
        simp only [f, Real.log_div (hk.partialPartitionFn_pos _).ne' ha_pos.ne']; ring
      rw [hsub]
      exact hlip n z.1 z'.1 h1 h2
  have hconc := (hE1 μ ν (pairedProfileCenter d bk x)
    (fun y hy => pairedLocalMeasure_supp_isPartialPairing hk hS_pos y hy)
    (fun _ _ hg1 hg2 hp => pairedLocalMeasure_profile_uniform heven hk hS_pos hg1 hg2 hp)
    hprof_tail hL hLipH).2
  -- Eliminate the dummy product mark `Measure.pi ν` from integrals and probabilities.
  have hint_prod : (∫ z, H (z.1.1, z.1.2, z.2) ∂(μ.prod (Measure.pi ν))) = ∫ y, f y.1 ∂μ := by
    rw [integral_prod _ Integrable.of_finite]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change (∫ _ξ, f y.1 ∂Measure.pi ν) = f y.1
    rw [integral_const, probReal_univ, one_smul]
  have hprob_prod : ∀ P_pred : RegPairing d n × (Fin n → Ω × Ω) → Prop,
      (μ.prod (Measure.pi ν)).real {z | P_pred z.1} = μ.real {y | P_pred y} := fun P_pred => by
    have hset : {z : (RegPairing d n × (Fin n → Ω × Ω)) × (Fin n → Bool) | P_pred z.1} =
        {y | P_pred y} ×ˢ Set.univ := by ext z; simp
    rw [Measure.real, Measure.real, hset, Measure.prod_prod, measure_univ, mul_one]
  let mH : ℝ := ∫ y, f y.1 ∂μ
  -- Step 2a: Paley–Zygmund + concentration at `ε / 4` forces `mH ≤ (ε / 2) * n`.
  have hmH_le : mH ≤ (ε / 2) * (n : ℝ) := by
    have hPZ := paley_zygmund_cutoff_mass heven hk B hC_star hS_pos hCn_le (hη_le.trans hη_h)
    have htail4 : μ.real {y | (ε / 4) * (n : ℝ) < |f y.1 - mH|} ≤
        C' * Real.exp (-c' * ((n : ℝ) * (ε / 4) ^ 2 / L ^ 2)) := by
      have h := hconc (ε / 4) (by positivity) hK_n
      rwa [hint_prod, hprob_prod (fun y => (ε / 4) * (n : ℝ) < |f y.1 - mH|)] at h
    by_contra hgt; push Not at hgt
    have hsub : {y : RegPairing d n × (Fin n → Ω × Ω) | f y.1 ≤ Real.log (4 * C_star)} ⊆
        {y | (ε / 4) * (n : ℝ) < |f y.1 - mH|} := fun y hy => by
      have hy' : f y.1 ≤ Real.log (4 * C_star) := hy
      have hpos : (ε / 4) * (n : ℝ) < mH - f y.1 := by linarith
      exact hpos.trans_le (by rw [abs_sub_comm]; exact le_abs_self _)
    have hcontr : 1 / (16 * C_star) ≤ C' * Real.exp (-c' * ((n : ℝ) * (ε / 4) ^ 2 / L ^ 2)) :=
      hPZ.trans ((measureReal_mono hsub).trans htail4)
    linarith
  -- Step 2b: Concentration at `ε / 2` bounds `ℙ_{ℚ_B}(E_n^c)`.
  let E : Set (RegPairing d n) := {g | partialPartitionFn bk g x ≤ a * Real.exp (ε * (n : ℝ))}
  have hqB_Ec : μ.real {y | y.1 ∈ Eᶜ} ≤ C' * Real.exp (-((c' / 4) * ε ^ 2 / L ^ 2) * (n : ℝ)) := by
    have hK2 : K * Real.log ((n : ℝ) + 1) ≤ (n : ℝ) * (ε / 2) ^ 2 / L ^ 2 := by
      refine hK_n.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg L))
      have : (ε / 4) ^ 2 ≤ (ε / 2) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg n)
    have htail2 : μ.real {y | (ε / 2) * (n : ℝ) < |f y.1 - mH|} ≤
        C' * Real.exp (-c' * ((n : ℝ) * (ε / 2) ^ 2 / L ^ 2)) := by
      have h := hconc (ε / 2) (by positivity) hK2
      rwa [hint_prod, hprob_prod (fun y => (ε / 2) * (n : ℝ) < |f y.1 - mH|)] at h
    have hsub : {y : RegPairing d n × (Fin n → Ω × Ω) | y.1 ∈ Eᶜ} ⊆
        {y | (ε / 2) * (n : ℝ) < |f y.1 - mH|} := fun y hy => by
      have hgtZ : a * Real.exp (ε * (n : ℝ)) < partialPartitionFn bk y.1 x := not_le.mp hy
      have hgt_f : ε * (n : ℝ) < f y.1 := by
        dsimp only [f]
        have hdiv : Real.exp (ε * (n : ℝ)) < partialPartitionFn bk y.1 x / a :=
          (lt_div_iff₀' ha_pos).mpr hgtZ
        have hlog := Real.log_lt_log (Real.exp_pos _) hdiv
        rwa [Real.log_exp] at hlog
      exact (by linarith : (ε / 2) * (n : ℝ) < f y.1 - mH).trans_le (le_abs_self _)
    have hexp_eq : -c' * ((n : ℝ) * (ε / 2) ^ 2 / L ^ 2) =
        -((c' / 4) * ε ^ 2 / L ^ 2) * (n : ℝ) := by ring
    rw [hexp_eq] at htail2
    exact (measureReal_mono hsub).trans htail2
  -- Step 2c: Bound the three truncation terms.
  have hη_cm : (∫ g, ((partialPartitionFn bk g x) ^ 2 - partialLocalSecondMoment bk B g x) /
      partialPartitionFn bk g x ∂cmMeasure d n) / a ≤ Real.exp (-2 * γ₀ * (n : ℝ)) := by
    rw [← planted_nonB_overlap_eq_cm_ratio heven hk B]; exact hη_le
  have hterm2 : (∫ g, (if g ∈ Eᶜ then partialLocalSecondMoment bk B g x else 0) ∂cmMeasure d n) /
      a ^ 2 ≤ C_star * C' * Real.exp (-c_rate * (n : ℝ)) := by
    have hrew := pairedLocalMeasure_real_fst heven hk hS_pos Eᶜ
    have hnum_eq : (∫ g, (if g ∈ Eᶜ then partialLocalSecondMoment bk B g x else 0)
          ∂cmMeasure d n) = S * μ.real {y | y.1 ∈ Eᶜ} := by
      have hμ_eq : μ.real {y | y.1 ∈ Eᶜ} =
          (∫ g, (if g ∈ Eᶜ then partialLocalSecondMoment bk B g x else 0) ∂cmMeasure d n) / S := by
        dsimp only [μ, S]
        rw [hrew]
        congr 1
        exact integral_congr_ae (Eventually.of_forall fun g => by by_cases h : g ∈ Eᶜ <;> simp [h])
      rw [hμ_eq, mul_div_cancel₀ _ hS_pos.ne']
    have heq : (∫ g, (if g ∈ Eᶜ then partialLocalSecondMoment bk B g x else 0) ∂cmMeasure d n) /
        a ^ 2 = (S / a ^ 2) * μ.real {y | y.1 ∈ Eᶜ} := by
      rw [hnum_eq]; ring
    rw [heq]
    have hcr : c_rate ≤ (c' / 4) * ε ^ 2 / L ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
    calc (S / a ^ 2) * μ.real {y | y.1 ∈ Eᶜ}
        ≤ C_star * (C' * Real.exp (-((c' / 4) * ε ^ 2 / L ^ 2) * (n : ℝ))) :=
          mul_le_mul hCn_le hqB_Ec measureReal_nonneg hC_star.le
      _ ≤ C_star * (C' * Real.exp (-c_rate * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hcr) (Nat.cast_nonneg n)))
            hC'.le) hC_star.le
      _ = C_star * C' * Real.exp (-c_rate * (n : ℝ)) := by ring
  have hterm1 : (∫ g, (if g ∈ Eᶜ then partialPartitionFn bk g x else 0) ∂cmMeasure d n) / a ≤
      (1 + C_star) * Real.exp (-c_rate * (n : ℝ)) := by
    have hpt : ∀ g : RegPairing d n,
        (if g ∈ Eᶜ then partialPartitionFn bk g x else 0) ≤
          ((partialPartitionFn bk g x) ^ 2 - partialLocalSecondMoment bk B g x) /
            partialPartitionFn bk g x +
          partialLocalSecondMoment bk B g x / (a * Real.exp (ε * (n : ℝ))) := fun g => by
      have hZ_pos := hk.partialPartitionFn_pos g
      have hdiff_nn : 0 ≤ (partialPartitionFn bk g x) ^ 2 - partialLocalSecondMoment bk B g x :=
        sub_nonneg.mpr (partialLocalSecondMoment_le_sq hk B g)
      have hS_nn := partialLocalSecondMoment_nonneg hk B g
      by_cases hg : g ∈ Eᶜ
      · simp only [hg, ↓reduceIte]
        have hgtZ : a * Real.exp (ε * (n : ℝ)) < partialPartitionFn bk g x := not_le.mp hg
        have hsplit : partialPartitionFn bk g x =
            ((partialPartitionFn bk g x) ^ 2 - partialLocalSecondMoment bk B g x) /
              partialPartitionFn bk g x +
            partialLocalSecondMoment bk B g x / partialPartitionFn bk g x := by
          field_simp [hZ_pos.ne']; ring
        calc partialPartitionFn bk g x
            = ((partialPartitionFn bk g x) ^ 2 - partialLocalSecondMoment bk B g x) /
                partialPartitionFn bk g x +
              partialLocalSecondMoment bk B g x / partialPartitionFn bk g x := hsplit
          _ ≤ ((partialPartitionFn bk g x) ^ 2 - partialLocalSecondMoment bk B g x) /
                partialPartitionFn bk g x +
              partialLocalSecondMoment bk B g x / (a * Real.exp (ε * (n : ℝ))) :=
            add_le_add le_rfl (div_le_div_of_nonneg_left hS_nn (by positivity) hgtZ.le)
      · simp only [hg, ↓reduceIte]
        exact add_nonneg (div_nonneg hdiff_nn hZ_pos.le) (div_nonneg hS_nn (by positivity))
    have hint := integral_mono (μ := cmMeasure d n) Integrable.of_finite Integrable.of_finite hpt
    rw [integral_add Integrable.of_finite Integrable.of_finite, integral_div] at hint
    have hcr1 : c_rate ≤ 2 * γ₀ := by
      have : c_rate ≤ ε := min_le_left _ _
      dsimp only [ε] at this; linarith
    have hcr2 : c_rate ≤ ε := min_le_left _ _
    calc (∫ g, (if g ∈ Eᶜ then partialPartitionFn bk g x else 0) ∂cmMeasure d n) / a
        ≤ (∫ g, ((partialPartitionFn bk g x) ^ 2 - partialLocalSecondMoment bk B g x) /
            partialPartitionFn bk g x ∂cmMeasure d n) / a +
          (S / (a * Real.exp (ε * (n : ℝ)))) / a := by
          rw [← add_div]; exact div_le_div_of_nonneg_right hint ha_pos.le
      _ = (∫ g, ((partialPartitionFn bk g x) ^ 2 - partialLocalSecondMoment bk B g x) /
            partialPartitionFn bk g x ∂cmMeasure d n) / a +
          (S / a ^ 2) * Real.exp (-ε * (n : ℝ)) := by
          congr 1; rw [neg_mul, Real.exp_neg]; field_simp [ha_pos.ne', (Real.exp_pos _).ne']
      _ ≤ Real.exp (-2 * γ₀ * (n : ℝ)) + C_star * Real.exp (-ε * (n : ℝ)) :=
          add_le_add hη_cm (mul_le_mul_of_nonneg_right hCn_le (Real.exp_pos _).le)
      _ ≤ Real.exp (-c_rate * (n : ℝ)) + C_star * Real.exp (-c_rate * (n : ℝ)) :=
          add_le_add (Real.exp_le_exp.mpr (by
              rw [show -2 * γ₀ * (n : ℝ) = -(2 * γ₀) * (n : ℝ) by ring]
              exact mul_le_mul_of_nonneg_right (neg_le_neg hcr1) (Nat.cast_nonneg n)))
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_right (neg_le_neg hcr2) (Nat.cast_nonneg n))) hC_star.le)
      _ = (1 + C_star) * Real.exp (-c_rate * (n : ℝ)) := by ring
  have hterm3 : (∫ g, (if g ∈ E then (partialPartitionFn bk g x) ^ 2 -
      partialLocalSecondMoment bk B g x else 0) ∂cmMeasure d n) / a ^ 2 ≤
      Real.exp (-c_rate * (n : ℝ)) := by
    have hpt : ∀ g : RegPairing d n,
        (if g ∈ E then (partialPartitionFn bk g x) ^ 2 - partialLocalSecondMoment bk B g x else 0) ≤
          (a * Real.exp (ε * (n : ℝ))) *
            (((partialPartitionFn bk g x) ^ 2 - partialLocalSecondMoment bk B g x) /
              partialPartitionFn bk g x) := fun g => by
      have hZ_pos := hk.partialPartitionFn_pos g
      have hdiff_nn : 0 ≤ (partialPartitionFn bk g x) ^ 2 - partialLocalSecondMoment bk B g x :=
        sub_nonneg.mpr (partialLocalSecondMoment_le_sq hk B g)
      by_cases hg : g ∈ E
      · simp only [hg, ↓reduceIte]
        have hleZ : partialPartitionFn bk g x ≤ a * Real.exp (ε * (n : ℝ)) := hg
        have heq : (partialPartitionFn bk g x) ^ 2 - partialLocalSecondMoment bk B g x =
            partialPartitionFn bk g x *
              (((partialPartitionFn bk g x) ^ 2 - partialLocalSecondMoment bk B g x) /
                partialPartitionFn bk g x) := by field_simp [hZ_pos.ne']
        calc (partialPartitionFn bk g x) ^ 2 - partialLocalSecondMoment bk B g x
            = partialPartitionFn bk g x *
                (((partialPartitionFn bk g x) ^ 2 - partialLocalSecondMoment bk B g x) /
                  partialPartitionFn bk g x) := heq
          _ ≤ (a * Real.exp (ε * (n : ℝ))) *
                (((partialPartitionFn bk g x) ^ 2 - partialLocalSecondMoment bk B g x) /
                  partialPartitionFn bk g x) :=
            mul_le_mul_of_nonneg_right hleZ (div_nonneg hdiff_nn hZ_pos.le)
      · simp only [hg, ↓reduceIte]
        exact mul_nonneg (by positivity) (div_nonneg hdiff_nn hZ_pos.le)
    have hint := integral_mono (μ := cmMeasure d n) Integrable.of_finite Integrable.of_finite hpt
    rw [integral_const_mul] at hint
    have hcr3 : c_rate ≤ 2 * γ₀ - ε := (min_le_right _ _).trans (min_le_left _ _)
    calc (∫ g, (if g ∈ E then (partialPartitionFn bk g x) ^ 2 -
            partialLocalSecondMoment bk B g x else 0) ∂cmMeasure d n) / a ^ 2
        ≤ (a * Real.exp (ε * (n : ℝ)) *
            ∫ g, ((partialPartitionFn bk g x) ^ 2 - partialLocalSecondMoment bk B g x) /
              partialPartitionFn bk g x ∂cmMeasure d n) / a ^ 2 :=
          div_le_div_of_nonneg_right hint (sq_nonneg a)
      _ = Real.exp (ε * (n : ℝ)) *
            ((∫ g, ((partialPartitionFn bk g x) ^ 2 - partialLocalSecondMoment bk B g x) /
              partialPartitionFn bk g x ∂cmMeasure d n) / a) := by
          field_simp [ha_pos.ne']
      _ ≤ Real.exp (ε * (n : ℝ)) * Real.exp (-2 * γ₀ * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hη_cm (Real.exp_pos _).le
      _ = Real.exp (-(2 * γ₀ - ε) * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-c_rate * (n : ℝ)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hcr3) (Nat.cast_nonneg n))
  -- Combine all three terms and absorb `(2 + C_star + C_star * C')` into half the exponent.
  have ht1_eq : (∫ g, (if g ∈ Eᶜ then partialPartitionFn bk g x else 0) ∂cmMeasure d n) / a ≤
      (1 + C_star) * Real.exp (-c_rate * (n : ℝ)) := by
    refine le_trans (div_le_div_of_nonneg_right (le_of_eq ?_) ha_pos.le) hterm1
    exact integral_congr_ae (Eventually.of_forall fun g => by by_cases h : g ∈ Eᶜ <;> simp [h])
  have ht2_eq : (∫ g, (if g ∈ Eᶜ then partialLocalSecondMoment bk B g x else 0) ∂cmMeasure d n) /
      a ^ 2 ≤ C_star * C' * Real.exp (-c_rate * (n : ℝ)) := by
    refine le_trans (div_le_div_of_nonneg_right (le_of_eq ?_) (sq_nonneg a)) hterm2
    exact integral_congr_ae (Eventually.of_forall fun g => by by_cases h : g ∈ Eᶜ <;> simp [h])
  have ht3_eq : (∫ g, (if g ∈ E then (partialPartitionFn bk g x) ^ 2 -
      partialLocalSecondMoment bk B g x else 0) ∂cmMeasure d n) / a ^ 2 ≤
      Real.exp (-c_rate * (n : ℝ)) := by
    refine le_trans (div_le_div_of_nonneg_right (le_of_eq ?_) (sq_nonneg a)) hterm3
    exact integral_congr_ae (Eventually.of_forall fun g => by by_cases h : g ∈ E <;> simp [h])
  calc (∫ g, (if g ∈ Eᶜ then partialPartitionFn bk g x else 0) ∂cmMeasure d n) / a +
        (∫ g, (if g ∈ Eᶜ then partialLocalSecondMoment bk B g x else 0) ∂cmMeasure d n) / a ^ 2 +
        (∫ g, (if g ∈ E then (partialPartitionFn bk g x) ^ 2 -
          partialLocalSecondMoment bk B g x else 0) ∂cmMeasure d n) / a ^ 2
      ≤ (1 + C_star) * Real.exp (-c_rate * (n : ℝ)) +
          C_star * C' * Real.exp (-c_rate * (n : ℝ)) + Real.exp (-c_rate * (n : ℝ)) :=
        add_le_add (add_le_add ht1_eq ht2_eq) ht3_eq
    _ = (2 + C_star + C_star * C') * Real.exp (-c_rate * (n : ℝ)) := by ring
    _ = Real.exp (Real.log (2 + C_star + C_star * C')) * Real.exp (-c_rate * (n : ℝ)) := by
        rw [Real.exp_log (by positivity)]
    _ = Real.exp (Real.log (2 + C_star + C_star * C') + -c_rate * (n : ℝ)) :=
        (Real.exp_add _ _).symm
    _ ≤ Real.exp (-((1 / 2) * c_rate) * (n : ℝ)) := Real.exp_le_exp.mpr (by linarith)

/-- **Step 3 of Appendix E.4 (Quantitative Potts truncation exponent near `t = 0`)**:
given `x`-uniform local second-moment bounds (`c_star ≤ S_n`, `S_n / a_n^2 ≤ C_star`), an
`x`-uniform local quadratic gap `γ_B > 0` on `B`, and planted overlap decay with quantitative rate
`γ₀(x) = c_γ * (1 + log (1 / x)) ^ (-2 : ℤ)` across `x ∈ (0, x_star]` (`q ≥ 2`, `x_star ≤ 1`),
there exists `c₂ > 0` independent of `x` such that Eq. `eq:three-truncation-errors` holds at every
`x ∈ (0, x_star]` with exponent `c₂ * (1 + log (1 / x)) ^ (-6 : ℤ)`. -/
theorem quantitative_potts_truncation_exponent {d q : ℕ} (hd : 3 ≤ d) (hq : 2 ≤ q)
    {x_star c_star C_star γ_B c_γ : ℝ} (hx_star1 : x_star ≤ 1)
    (hc_star : 0 < c_star) (hC_star : 0 < C_star) (hγ_B : 0 < γ_B) (hc_γ : 0 < c_γ)
    (B : Set (Fin q → Fin q → ℝ))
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
        Real.exp (-2 * (c_γ * (1 + Real.log (1 / x)) ^ (-2 : ℤ)) * (n : ℝ))) :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ x ∈ Set.Ioc (0 : ℝ) x_star,
        let ε := (c_γ * (1 + Real.log (1 / x)) ^ (-2 : ℤ)) / 2
        ∀ᶠ n : ℕ in admissibleFilter d,
          let a := partialFirstMoment d n (d * n / 2) (pottsKernel d q) x
          let E : Set (RegPairing d n) :=
            {g | partialPartitionFn (pottsKernel d q) g x ≤ a * Real.exp (ε * (n : ℝ))}
          open scoped Classical in
          (∫ g, (if g ∈ Eᶜ then partialPartitionFn (pottsKernel d q) g x else 0) ∂cmMeasure d n) /
            a +
          (∫ g, (if g ∈ Eᶜ then partialLocalSecondMoment (pottsKernel d q) B g x else 0)
            ∂cmMeasure d n) / a ^ 2 +
          (∫ g, (if g ∈ E then (partialPartitionFn (pottsKernel d q) g x) ^ 2 -
            partialLocalSecondMoment (pottsKernel d q) B g x else 0) ∂cmMeasure d n) / a ^ 2 ≤
            Real.exp (-(c₂ * (1 + Real.log (1 / x)) ^ (-6 : ℤ)) * (n : ℝ)) := by
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  obtain ⟨C_prof, c_prof, A_prof, hC_prof, hc_prof, hA_prof, htail⟩ :=
    pairedLocalMeasure_profile_tail_of_quad_gap (d := d) (Ω := Fin q) (by omega) hc_star hγ_B
  obtain ⟨c_conc, hc_conc, hstep2⟩ :=
    quantitative_three_truncation_errors (d := d) (Ω := Fin q) hC_prof hc_prof hA_prof hC_star
  let c₂ : ℝ := (1 / 2) * min (c_γ / 2) (c_conc * c_γ ^ 2 / 4)
  refine ⟨c₂, by positivity, fun x hx => ?_⟩
  have hx0 : 0 < x := hx.1
  have hx1 : x ≤ 1 := hx.2.trans hx_star1
  have hk := safeBetheKernel_potts d hq hx0 hx1
  let Lx : ℝ := 1 + Real.log (1 / x)
  have hLx1 : 1 ≤ Lx := by
    have : 1 ≤ 1 / x := (one_le_div hx0).mpr hx1
    linarith [Real.log_nonneg this]
  have hLx_pos : 0 < Lx := by linarith
  let γ₀ : ℝ := c_γ * Lx ^ (-2 : ℤ)
  have hγ₀ : 0 < γ₀ := mul_pos hc_γ (zpow_pos hLx_pos _)
  have hadm_ev : ∀ᶠ n : ℕ in admissibleFilter d, AdmissibleN d n :=
    Filter.mem_inf_of_right (Filter.mem_principal_self _)
  have hev_in : ∀ᶠ n : ℕ in admissibleFilter d,
      0 < partialLocalSecondMomentMean d n (pottsKernel d q) B x ∧
      partialLocalSecondMomentMean d n (pottsKernel d q) B x /
        (partialFirstMoment d n (d * n / 2) (pottsKernel d q) x) ^ 2 ≤ C_star ∧
      (open scoped Classical in
        ∫ y, (∑ τ : Fin n → Fin q,
          if empiricalOverlap y.2 τ ∉ B then partialGibbsProb (pottsKernel d q) y.1 x τ else 0)
          ∂plantedMeasure d n (pottsKernel d q) x) ≤ Real.exp (-2 * γ₀ * (n : ℝ)) ∧
      (∀ r : ℝ, 0 < r →
        (pairedLocalMeasure d n (pottsKernel d q) B x).real
          {y | r < profileL1Dist (profileOf y.1 y.2) (pairedProfileCenter d (pottsKernel d q) x)} ≤
          C_prof * ((n : ℝ) + 1) ^ A_prof * Real.exp (-c_prof * (n : ℝ) * r ^ 2)) := by
    filter_upwards [hmom_ov x hx, hadm_ev] with n ⟨hS_ge, hCn_le, hη_le⟩ hadm
    have hn1 : 1 ≤ n := by have := hadm.2.1; omega
    exact ⟨hc_star.trans_le hS_ge, hCn_le, hη_le,
      htail hk B hn1 hadm.2.2 hS_ge (hgap x hx)⟩
  obtain ⟨_, hmain⟩ := hstep2 hk B hLx_pos hγ₀
    (fun n g g' _ _ => potts_log_partialPartitionFn_edgeLip hq hx0 hx1 n g g') hev_in
  have hc2_le : c₂ * Lx ^ (-6 : ℤ) ≤
      (1 / 2) * min (γ₀ / 2) (min (2 * γ₀ - γ₀ / 2) (c_conc * (γ₀ / 2) ^ 2 / Lx ^ 2)) := by
    have hpow_le : Lx ^ (-6 : ℤ) ≤ Lx ^ (-2 : ℤ) :=
      zpow_le_zpow_right₀ hLx1 (by norm_num)
    have h1 : c₂ * Lx ^ (-6 : ℤ) ≤ (1 / 2) * (γ₀ / 2) := by
      have hm : c₂ ≤ (1 / 2) * (c_γ / 2) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
      calc c₂ * Lx ^ (-6 : ℤ)
          ≤ ((1 / 2) * (c_γ / 2)) * Lx ^ (-2 : ℤ) :=
            mul_le_mul hm hpow_le (zpow_pos hLx_pos _).le (by positivity)
        _ = (1 / 2) * (γ₀ / 2) := by dsimp only [γ₀]; ring
    have h2 : c₂ * Lx ^ (-6 : ℤ) ≤ (1 / 2) * (2 * γ₀ - γ₀ / 2) := by
      have : (1 / 2) * (γ₀ / 2) ≤ (1 / 2) * (2 * γ₀ - γ₀ / 2) := by linarith
      exact h1.trans this
    have h3 : c₂ * Lx ^ (-6 : ℤ) ≤ (1 / 2) * (c_conc * (γ₀ / 2) ^ 2 / Lx ^ 2) := by
      have hm : c₂ ≤ (1 / 2) * (c_conc * c_γ ^ 2 / 4) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
      have hzpow : Lx ^ (-6 : ℤ) = (Lx ^ (-2 : ℤ)) ^ 2 / Lx ^ 2 := by
        rw [_root_.zpow_neg, _root_.zpow_neg, show (6 : ℤ) = (6 : ℕ) from rfl,
          show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, zpow_natCast]
        field_simp [hLx_pos.ne']
      calc c₂ * Lx ^ (-6 : ℤ)
          ≤ ((1 / 2) * (c_conc * c_γ ^ 2 / 4)) * Lx ^ (-6 : ℤ) :=
            mul_le_mul_of_nonneg_right hm (zpow_pos hLx_pos _).le
        _ = (1 / 2) * (c_conc * (γ₀ / 2) ^ 2 / Lx ^ 2) := by rw [hzpow]; dsimp only [γ₀]; ring
    have hmin : min (γ₀ / 2) (min (2 * γ₀ - γ₀ / 2) (c_conc * (γ₀ / 2) ^ 2 / Lx ^ 2)) ≥
        2 * (c₂ * Lx ^ (-6 : ℤ)) :=
      le_min (by linarith) (le_min (by linarith) (by linarith))
    linarith
  filter_upwards [hmain] with n hn
  exact hn.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hc2_le) (Nat.cast_nonneg n)))

end QuantitativeTruncation

end Papers.arxiv_2610_40510
