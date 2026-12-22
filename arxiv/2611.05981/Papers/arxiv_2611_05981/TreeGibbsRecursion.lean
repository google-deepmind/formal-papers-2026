module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/


public import Papers.arxiv_2611_05981.TreeGibbsKids
public import Papers.arxiv_2611_05981.WeakStationary
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# The pair law of the Gibbs measure satisfies the tree recursion

For every boundary law `P` on `(0,1)` the pair of Definition 6.1 satisfies the recursion of
Definition 6.3. The boundary law, the calibration of the two root probabilities and the
normalisation of the reweighting are consequences of the definition as a Gibbs measure.
-/

namespace Papers.arxiv_2611_05981.TreeGibbs

public section

noncomputable section

open Finset PoissonTree TreeUpdate Weak MeasureTheory Measure ProbabilityTheory Ordinary Pinning
  LocalLaw
open scoped NNReal ENNReal

variable {d N : ℕ} {D : ℝ≥0} {P : ProbabilityMeasure BitProb} {r : ℕ}

/-- The boundary weights lie in the open unit interval almost surely. -/
abbrev Proper (P : ProbabilityMeasure BitProb) : Prop :=
  ∀ᵐ x ∂(P : Measure BitProb), ((x : BitProb) : ℝ) ∈ Set.Ioo (0 : ℝ) 1

theorem weights_ae (hP : Proper P) :
    ∀ᵐ s ∂experiment d D P, ∀ v, (s.2 v : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ae_all_iff.mpr fun v ↦ ?_
  have h : MeasurePreserving (fun s : Weighted d ↦ s.2 v) (experiment d D P)
      (P : Measure BitProb) :=
    (measurePreserving_eval_infinitePi (fun _ : Node d ↦ (P : Measure BitProb)) v).comp
      measurePreserving_snd
  exact h.quasiMeasurePreserving.ae hP

theorem children_ae (n : ℕ) (hP : Proper P) :
    ∀ᵐ t ∂(Measure.pi fun _ : Fin n ↦ experiment d D P), ∀ i v,
      ((t i).2 v : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
  ae_all_iff.mpr fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ experiment d D P)
    i).quasiMeasurePreserving.ae (weights_ae hP)

theorem mean_lintegral {X : Type} [MeasurableSpace X] (μ : ProbabilityMeasure X) {f : X → ℝ}
    (hf : Measurable f) (h : ∀ x, 0 ≤ f x) :
    mean μ f = (∫⁻ x, ENNReal.ofReal (f x) ∂(μ : Measure X)).toReal :=
  integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall h) hf.aestronglyMeasurable

/-- The reweighted observable of Definition 6.3. -/
@[expose] def tilt (f : Observation → ℝ) (z : Star Observation d N) : ℝ :=
  mass post z / mass pre z * f (output z)

theorem tilt_measurable {f : Observation → ℝ} (hf : Continuous f) :
    Measurable (tilt (d := d) (N := N) f) := by
  obtain ⟨_, _, hb⟩ := bounded hf
  exact ((mass_continuous continuous_post).measurable.div
    (mass_continuous continuous_pre).measurable).mul (output_score hf hb).measurable

theorem tilt_nonneg {f : Observation → ℝ} (hf : ∀ x, 0 ≤ f x) (z : Star Observation d N) :
    0 ≤ tilt f z :=
  mul_nonneg (div_nonneg (mass_nonneg (fun z ↦ z.2.property) _)
    (mass_nonneg (fun z ↦ z.1.property) _)) (hf _)

/-- One step of the recursion, for nonnegative observables. -/
theorem step_lintegral (hd : 0 < d) (hP : Proper P)
    {f : Observation → ℝ} (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂(gibbsPair d D P (r + 1) : Measure Observation) =
      ∑' N, poissonMeasure D {N} * ∫⁻ z, ENNReal.ofReal (tilt f z)
        ∂(starLaw (gibbsPair d D P r) d N : Measure (Star Observation d N)) := by
  have hm (N : ℕ) : Measurable fun z : Star Observation d N ↦ ENNReal.ofReal (tilt f z) :=
    (tilt_measurable hf).ennreal_ofReal
  have hL (N : ℕ) (s : Fin N → Signs d) : Measurable fun t : Fin (N * d) → Weighted d ↦
      ∫⁻ o, ENNReal.ofReal (tilt f (o, s)) ∂kids r t :=
    (measurable_lintegral ((hm N).comp (measurable_id.prodMk measurable_const))).comp
      (kids_measurable _ r)
  simp only [star_tonelli (hm _)]
  rw [← root_tonelli (fun N s t ↦ ∫⁻ o, ENNReal.ofReal (tilt f (o, s)) ∂kids r t) hL]
  change ∫⁻ x, _ ∂((experiment d D P).bind
    fun s ↦ (pairGiven s.1 s.2 (r + 1) : Measure Observation)) = _
  rw [lintegral_bind (given_measurable d (r + 1)).aemeasurable
    hf.measurable.ennreal_ofReal.aemeasurable]
  exact lintegral_congr_ae ((weights_ae hP).mono fun s hs ↦ given_step hd hs h0)

theorem mean_gibbs {F : Observation → ℝ} (hF : Continuous F) :
    mean (gibbsPair d D P r) F = ∫ s, mean (pairGiven s.1 s.2 r) F ∂experiment d D P := by
  let κ : Kernel (Weighted d) Observation := ⟨fun s ↦ pairGiven s.1 s.2 r, given_measurable d r⟩
  let ι : Kernel Unit (Weighted d) := Kernel.const Unit (experiment d D P)
  have h : (κ ∘ₖ ι) () = (gibbsPair d D P r : Measure Observation) := by
    rw [Kernel.comp_apply, Kernel.const_apply]
    rfl
  have hi : Integrable F ((κ ∘ₖ ι) ()) := h ▸ integrable (gibbsPair d D P r) hF
  have hh := Kernel.integral_comp hi
  rw [h] at hh
  exact hh

theorem mean_given {s : Weighted d} (h : partition s.1 s.2 r ≠ 0) (F : Observation → ℝ) :
    mean (pairGiven s.1 s.2 r) F =
      ∑ T ∈ whole s.1 r, share r s T * F (look s.1 s.2 r T) := by
  rw [pairGiven, mean_pack, E, sum_spins]
  exact sum_congr rfl fun T _ ↦ by
    rw [gibbs_wt h, gibbsWeight_spins, partition_total, observe_look h, share]

theorem gibbs_calibrated (hd : 0 < d) (hP : Proper P) :
    Calibrated (gibbsPair d D P r) := by
  intro f hf
  have h1 : Continuous fun x : Observation ↦ f x.1 * post x :=
    (hf.comp continuous_fst).mul continuous_post
  have h2 : Continuous fun x : Observation ↦ f x.1 * pre x :=
    (hf.comp continuous_fst).mul continuous_pre
  rw [mean_gibbs h1, mean_gibbs h2]
  refine integral_congr_ae ((weights_ae hP).mono fun s hs ↦ ?_)
  have hz := (partition_pos hd s.1 s.2 hs r).ne'
  simp only [mean_given hz]
  let q : BitProb := ⟨quot s.1 s.2 r (whole s.1 r), quot_mem _ _ _ _⟩
  have h1 : ∑ T ∈ whole s.1 r, share r s T *
      (f (look s.1 s.2 r T).1 * post (look s.1 s.2 r T)) = f q * q := by
    rw [show (q : ℝ) = _ from (share_average s).symm, mul_sum]
    exact sum_congr rfl fun T _ ↦ mul_left_comm _ _ _
  have h2 : ∑ T ∈ whole s.1 r, share r s T *
      (f (look s.1 s.2 r T).1 * pre (look s.1 s.2 r T)) = f q * q := by
    rw [← one_mul (f q * q), ← share_total hz, sum_mul]
    rfl
  rw [h1, h2]

theorem gibbs_proper (hd : 0 < d) (hP : Proper P) :
    ∀ᵐ x ∂(gibbsPair d D P r : Measure Observation), pre x ∈ Set.Ioo (0 : ℝ) 1 := by
  have hm : MeasurableSet {x : Observation | pre x ∉ Set.Ioo (0 : ℝ) 1} :=
    (measurableSet_Ioo.preimage continuous_pre.measurable).compl
  rw [ae_iff]
  change ((experiment d D P).bind
    fun s ↦ (pairGiven s.1 s.2 r : Measure Observation)) _ = 0
  have hk : Measurable fun s : Weighted d ↦
      (pairGiven s.1 s.2 r : Measure Observation) {x | pre x ∉ Set.Ioo (0 : ℝ) 1} :=
    (measurable_coe hm).comp (given_measurable d r)
  rw [bind_apply hm (given_measurable d r).aemeasurable, lintegral_eq_zero_iff hk]
  refine (weights_ae hP).mono fun s hs ↦ ?_
  refine ae_iff.mp (pack_ae (gibbs s.1 s.2 r) (observe s.1 s.2 r)
    (P := fun x ↦ pre x ∈ Set.Ioo (0 : ℝ) 1) fun σ ↦ ?_)
  change marginal s.1 s.2 r ∈ _
  rw [marginal_quot (partition_pos hd s.1 s.2 hs r).ne']
  exact (interior hd s.1 s.2 hs r).2

theorem kids_balance {t : Fin (N * d) → Weighted d}
    (ht : ∀ i, partition (t i).1 (t i).2 r ≠ 0) (s : Fin N → Signs d) (n : ℕ) :
    ∑ T ∈ Fintype.piFinset fun i ↦ whole (t i).1 r, (∏ i, share r (t i) (T i)) *
        smooth (mass pre) (mass post) n
          ((fun i ↦ look (t i).1 (t i).2 r (T i), s) : Star Observation d N) =
      ∑ T ∈ Fintype.piFinset fun i ↦ whole (t i).1 r, (∏ i, share r (t i) (T i)) *
        smooth (mass pre) (mass pre) n
          ((fun i ↦ look (t i).1 (t i).2 r (T i), s) : Star Observation d N) := by
  let c := normalizer (rows N d ℝ fun i ↦ quot (t i).1 (t i).2 r (whole (t i).1 r)) s
  have h1 : ∑ T ∈ Fintype.piFinset fun i ↦ whole (t i).1 r, ∏ i, share r (t i) (T i) = 1 := by
    rw [← prod_univ_sum]
    exact prod_eq_one fun i _ ↦ share_total (ht i)
  have hc (T : Fin (N * d) → Finset (Node d)) :
      mass pre ((fun i ↦ look (t i).1 (t i).2 r (T i), s) : Star Observation d N) = c := rfl
  simp only [smooth, hc]
  rw [← sum_mul, h1, one_mul]
  simp only [mul_left_comm _ (inverse n c), ← mul_sum]
  rw [mass_average ht s]

theorem gibbs_balance (hd : 0 < d) (hP : Proper P) (N : ℕ) :
    Balance (starLaw (gibbsPair d D P r) d N) (mass pre) (mass post) := by
  have ac := mass_continuous (d := d) (N := N) continuous_pre
  have bc := mass_continuous (d := d) (N := N) continuous_post
  have ap := mass_nonneg (d := d) (N := N) (g := pre) fun z ↦ z.1.property
  have bp := mass_nonneg (d := d) (N := N) (g := post) fun z ↦ z.2.property
  refine ⟨ac, bc, ap, bp, prior_positive hd N (gibbs_proper hd hP), fun n ↦ ?_⟩
  have hb := (smooth_continuous ac bc n).measurable
  have ha := (smooth_continuous ac ac n).measurable
  rw [mean_lintegral _ hb (smooth_pos ap bp n), mean_lintegral _ ha (smooth_pos ap ap n),
    star_tonelli hb.ennreal_ofReal, star_tonelli ha.ennreal_ofReal]
  refine congrArg ENNReal.toReal (lintegral_congr fun s ↦
    lintegral_congr_ae ((children_ae _ hP).mono fun t ht ↦ ?_))
  have hz (i) := (partition_pos hd (t i).1 (t i).2 (ht i) r).ne'
  exact (kids_sum hz fun o ↦ smooth_pos ap bp n (o, s)).trans
    ((congrArg ENNReal.ofReal (kids_balance hz s n)).trans
      (kids_sum hz fun o ↦ smooth_pos ap ap n (o, s)).symm)

end

end

end Papers.arxiv_2611_05981.TreeGibbs
