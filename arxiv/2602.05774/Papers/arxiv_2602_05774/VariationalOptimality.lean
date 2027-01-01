module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiandong Zou, Jianshu Li, Jing Huang, Pan
   Zhou, "Variational Speculative Decoding: Rethinking Draft Training from Token Likelihood to
   Sequence Acceptance", arXiv:2602.05774 (v6), https://arxiv.org/abs/2602.05774v6. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05774.Defs
import Papers.arxiv_2602_05774.SpeculativeDecoding
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Variational Identity, Optimality, and Advantage over KL-Only Training (`arXiv:2602.05774v6`)

Formalizes the variational optimality and ELBO-gap results of *Variational Speculative Decoding:
Rethinking Draft Training from Token Likelihood to Sequence Acceptance* (`arXiv:2602.05774v6`):

## Main results

* `toReal_klDiv_pmf_eq_sum_log`, `klDiv_pmf_eq_zero_iff`, `klDiv_minimizer_eq_target`: finite-PMF
  Kullback–Leibler divergence representation and zero-characterization under support inclusion.
* `vsdObjective_eq_log_marginalValidity_sub_klDiv`, `vsdObjective_le_log_marginalValidity`,
  `isGreatest_vsdObjective`, `existsUnique_maximizer_vsdObjective`: general fixed-`κ` variational
  identity, ELBO inequality (`eq:elbo_vi`), and unique posterior optimality.
* `stepVsdObjective_eq_log_marginalValidity_sub_klDiv`, `isGreatest_stepVsdObjective`,
  `stepVsdObjective_eq_log_marginalValidity_iff`, `existsUnique_maximizer_stepVsdObjective`,
  `exists_autoregressiveLaw_maximizer_stepVsdObjective`: Theorem 3 (`thm:variational_identity2`,
  `sec/method.tex:267-333`) and Appendix Theorem* (`thm:variational_identity22`,
  `sec/app.tex:372-593`) characterizing step-level EM variational optimality and its realization by
  an autoregressive law.
* `expect_log_le_log_marginalValidity`, `expect_log_lt_log_marginalValidity_of_nonconstant`,
  `better_than_kl_only`, `step_better_than_kl_only`: Theorem 2 (`thm:better_than_kl_only`,
  `sec/method.tex:185-226`, `sec/app.tex:279-365`) establishing the advantage of VSD over KL-only
  draft training and strict improvement under non-constant path validity.
* `selfVsdObjective_eq_zero_iff`, `exists_nondegenerate_vsd_witness`: zero-characterization of the
  self-evaluated VSD objective and an explicit non-degenerate witness on `Fin 2 → Bool`.

All declarations live in `namespace Papers.arxiv_2602_05774` and rely only on standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2602_05774

open scoped BigOperators ENNReal NNReal
open PaperLib.InformationTheory InformationTheory MeasureTheory

private theorem pmf_toMeasure_ac {α : Type*} [MeasurableSpace α] {p q : PMF α}
    (hsupp : ∀ z, q z ≠ 0 → p z ≠ 0) :
    q.toMeasure ≪ p.toMeasure := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hp ↦ ?_
  rw [PMF.toMeasure_apply p hs] at hp
  rw [PMF.toMeasure_apply q hs]
  rw [tsum_eq_zero_iff] at hp ⊢
  intro z
  by_cases hzs : z ∈ s
  · have hpz := hp z
    simp only [Set.indicator_of_mem hzs] at hpz ⊢
    by_contra hq
    exact hsupp z hq hpz
  · simp [Set.indicator_of_notMem hzs]

/-- On a finite discrete measurable space, `D_KL(q ‖ p)` is finite whenever `supp(q) ⊆ supp(p)`. -/
theorem klDiv_pmf_ne_top {α : Type*} [Finite α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {p q : PMF α} (hsupp : ∀ z, q z ≠ 0 → p z ≠ 0) :
    klDiv q.toMeasure p.toMeasure ≠ ∞ :=
  klDiv_ne_top (pmf_toMeasure_ac hsupp) Integrable.of_finite

/-- Finite-sum formula for `D_KL(q ‖ p)` on finite PMFs whenever `supp(q) ⊆ supp(p)`, without
requiring full support of `p`. -/
theorem toReal_klDiv_pmf_eq_sum_log {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {p q : PMF α} (hsupp : ∀ z, q z ≠ 0 → p z ≠ 0) :
    (klDiv q.toMeasure p.toMeasure).toReal =
      ∑ z : α, (q z).toReal * Real.log ((q z).toReal / (p z).toReal) := by
  have hac : q.toMeasure ≪ p.toMeasure := pmf_toMeasure_ac hsupp
  have huniv : q.toMeasure Set.univ = p.toMeasure Set.univ := by simp
  rw [toReal_klDiv_of_measure_eq hac huniv, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hqz : q.toMeasure.real {z} = (q z).toReal := by
    rw [Measure.real, PMF.toMeasure_apply_singleton q z (measurableSet_singleton z)]
  have hpz : p.toMeasure.real {z} = (p z).toReal := by
    rw [Measure.real, PMF.toMeasure_apply_singleton p z (measurableSet_singleton z)]
  rw [smul_eq_mul, hqz]
  by_cases hq : q z = 0
  · simp [hq]
  · have hp : p z ≠ 0 := hsupp z hq
    have hp_meas : p.toMeasure {z} ≠ 0 := by
      rw [PMF.toMeasure_apply_singleton p z (measurableSet_singleton z)]
      exact hp
    have hp_top : p.toMeasure {z} ≠ ∞ := by
      rw [PMF.toMeasure_apply_singleton p z (measurableSet_singleton z)]
      exact PMF.apply_ne_top p z
    rw [Measure.llr_eq_log_real_div_real_singleton q.toMeasure p.toMeasure z hp_meas hp_top,
      hqz, hpz]

/-- Under `supp(q) ⊆ supp(p)`, the real-valued KL divergence `(D_KL(q ‖ p)).toReal` vanishes if
and only if `q = p`. -/
theorem klDiv_pmf_eq_zero_iff {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {p q : PMF α} (hsupp : ∀ z, q z ≠ 0 → p z ≠ 0) :
    (klDiv q.toMeasure p.toMeasure).toReal = 0 ↔ q = p := by
  rw [ENNReal.toReal_eq_zero_iff, or_iff_left (klDiv_pmf_ne_top hsupp), klDiv_eq_zero_iff]
  exact PMF.toMeasure_injective.eq_iff

/-- KL-only optimality (`sec/method.tex:189-193`, `sec/app.tex:309-311`): `D_KL(q ‖ p) ≥ 0`,
`D_KL(p ‖ p) = 0`, and among distributions supported inside `supp(p)`, `q = p` is the unique
minimizer. -/
theorem klDiv_minimizer_eq_target {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (p q : PMF α) :
    0 ≤ (klDiv q.toMeasure p.toMeasure).toReal ∧
      (klDiv p.toMeasure p.toMeasure).toReal = 0 ∧
      ((∀ z, q z ≠ 0 → p z ≠ 0) →
        ((klDiv q.toMeasure p.toMeasure).toReal = 0 ↔ q = p)) := by
  refine ⟨ENNReal.toReal_nonneg, ?_, fun hsupp ↦ klDiv_pmf_eq_zero_iff hsupp⟩
  rw [klDiv_self, ENNReal.toReal_zero]

/-- General fixed-`κ` variational identity: for any candidate distribution `q` supported inside
`supp(p)`, `ℒ_VSD(q; p, κ) = log Z(p, κ) - D_KL(q ‖ pPost)`. -/
theorem vsdObjective_eq_log_marginalValidity_sub_klDiv {α : Type*} [Fintype α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (p : PMF α) (κ : α → ℝ) (hκ : ∀ z, 0 ≤ κ z) (hκ_pos : ∀ z, p z ≠ 0 → 0 < κ z)
    {q : PMF α} (hsupp : ∀ z, q z ≠ 0 → p z ≠ 0) :
    vsdObjective p q κ =
      Real.log (marginalValidity p κ) -
        (klDiv q.toMeasure
          (validPathPosterior p κ hκ (marginalValidity_pos p hκ hκ_pos)).toMeasure).toReal := by
  set hZ : 0 < marginalValidity p κ := marginalValidity_pos p hκ hκ_pos
  set pPost : PMF α := validPathPosterior p κ hκ hZ
  have hsupp_post : ∀ z, q z ≠ 0 → pPost z ≠ 0 := fun z hq ↦
    (validPathPosterior_ne_zero_iff p κ hκ hZ z).mpr ⟨hsupp z hq, hκ_pos z (hsupp z hq)⟩
  change (∑ z : α, (q z).toReal * Real.log (κ z)) - (klDiv q.toMeasure p.toMeasure).toReal = _
  rw [toReal_klDiv_pmf_eq_sum_log hsupp, toReal_klDiv_pmf_eq_sum_log hsupp_post]
  have hlogZ :
      Real.log (marginalValidity p κ) =
        ∑ z : α, (q z).toReal * Real.log (marginalValidity p κ) := by
    rw [← Finset.sum_mul, PMF.sum_toReal_eq_one q, one_mul]
  rw [hlogZ, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hq : q z = 0
  · simp [hq]
  · have hp : p z ≠ 0 := hsupp z hq
    have hκz : 0 < κ z := hκ_pos z hp
    have hq_pos : 0 < (q z).toReal := ENNReal.toReal_pos hq (PMF.apply_ne_top q z)
    have hp_pos : 0 < (p z).toReal := ENNReal.toReal_pos hp (PMF.apply_ne_top p z)
    have hpost_val : (pPost z).toReal = (p z).toReal * κ z / marginalValidity p κ :=
      validPathPosterior_apply_toReal p κ hκ hZ z
    have hnum_pos : 0 < (p z).toReal * κ z := mul_pos hp_pos hκz
    rw [hpost_val,
      Real.log_div hq_pos.ne' (div_pos hnum_pos hZ).ne',
      Real.log_div hnum_pos.ne' hZ.ne',
      Real.log_mul hp_pos.ne' hκz.ne',
      Real.log_div hq_pos.ne' hp_pos.ne']
    ring

/-- ELBO inequality (`eq:elbo_vi`): `ℒ_VSD(q; p, κ) ≤ log Z(p, κ)` for every candidate distribution
`q` supported inside `supp(p)`. -/
theorem vsdObjective_le_log_marginalValidity {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α]
    (p : PMF α) (κ : α → ℝ) (hκ : ∀ z, 0 ≤ κ z) (hκ_pos : ∀ z, p z ≠ 0 → 0 < κ z)
    {q : PMF α} (hsupp : ∀ z, q z ≠ 0 → p z ≠ 0) :
    vsdObjective p q κ ≤ Real.log (marginalValidity p κ) := by
  rw [vsdObjective_eq_log_marginalValidity_sub_klDiv p κ hκ hκ_pos hsupp]
  exact sub_le_self _ ENNReal.toReal_nonneg

/-- Tightness of the ELBO at the valid-path posterior: `ℒ_VSD(pPost; p, κ) = log Z(p, κ)`. -/
theorem vsdObjective_validPathPosterior {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α]
    (p : PMF α) (κ : α → ℝ) (hκ : ∀ z, 0 ≤ κ z) (hκ_pos : ∀ z, p z ≠ 0 → 0 < κ z) :
    vsdObjective p (validPathPosterior p κ hκ (marginalValidity_pos p hκ hκ_pos)) κ =
      Real.log (marginalValidity p κ) := by
  set hZ : 0 < marginalValidity p κ := marginalValidity_pos p hκ hκ_pos
  have hsupp_post : ∀ z, validPathPosterior p κ hκ hZ z ≠ 0 → p z ≠ 0 := fun z hz ↦
    ((validPathPosterior_ne_zero_iff p κ hκ hZ z).mp hz).1
  rw [vsdObjective_eq_log_marginalValidity_sub_klDiv p κ hκ hκ_pos hsupp_post,
    klDiv_self, ENNReal.toReal_zero, sub_zero]

/-- Characterization of equality in the fixed-`κ` ELBO: among distributions supported inside
`supp(p)`, `ℒ_VSD(q; p, κ) = log Z(p, κ)` if and only if `q` equals the valid-path posterior. -/
theorem vsdObjective_eq_log_marginalValidity_iff {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α]
    (p : PMF α) (κ : α → ℝ) (hκ : ∀ z, 0 ≤ κ z) (hκ_pos : ∀ z, p z ≠ 0 → 0 < κ z)
    {q : PMF α} (hsupp : ∀ z, q z ≠ 0 → p z ≠ 0) :
    vsdObjective p q κ = Real.log (marginalValidity p κ) ↔
      q = validPathPosterior p κ hκ (marginalValidity_pos p hκ hκ_pos) := by
  set hZ : 0 < marginalValidity p κ := marginalValidity_pos p hκ hκ_pos
  have hsupp_post : ∀ z, q z ≠ 0 → validPathPosterior p κ hκ hZ z ≠ 0 := fun z hq ↦
    (validPathPosterior_ne_zero_iff p κ hκ hZ z).mpr ⟨hsupp z hq, hκ_pos z (hsupp z hq)⟩
  rw [vsdObjective_eq_log_marginalValidity_sub_klDiv p κ hκ hκ_pos hsupp, sub_eq_self]
  exact klDiv_pmf_eq_zero_iff hsupp_post

/-- The fixed-`κ` VSD objective attains its maximum `log Z(p, κ)` over all candidate distributions
supported inside `supp(p)`. -/
theorem isGreatest_vsdObjective {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α]
    (p : PMF α) (κ : α → ℝ) (hκ : ∀ z, 0 ≤ κ z) (hκ_pos : ∀ z, p z ≠ 0 → 0 < κ z) :
    IsGreatest
      ((fun q ↦ vsdObjective p q κ) '' {q : PMF α | ∀ z, q z ≠ 0 → p z ≠ 0})
      (Real.log (marginalValidity p κ)) := by
  set hZ : 0 < marginalValidity p κ := marginalValidity_pos p hκ hκ_pos
  refine ⟨⟨validPathPosterior p κ hκ hZ,
    fun z hz ↦ ((validPathPosterior_ne_zero_iff p κ hκ hZ z).mp hz).1,
    vsdObjective_validPathPosterior p κ hκ hκ_pos⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact vsdObjective_le_log_marginalValidity p κ hκ hκ_pos hq

/-- Uniqueness of the fixed-`κ` VSD maximizer: there is a unique distribution `q` supported inside
`supp(p)` achieving `log Z(p, κ)`, namely `validPathPosterior`. -/
theorem existsUnique_maximizer_vsdObjective {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α]
    (p : PMF α) (κ : α → ℝ) (hκ : ∀ z, 0 ≤ κ z) (hκ_pos : ∀ z, p z ≠ 0 → 0 < κ z) :
    ∃! q : PMF α,
      (∀ z, q z ≠ 0 → p z ≠ 0) ∧ vsdObjective p q κ = Real.log (marginalValidity p κ) := by
  set hZ : 0 < marginalValidity p κ := marginalValidity_pos p hκ hκ_pos
  refine ⟨validPathPosterior p κ hκ hZ,
    ⟨fun z hz ↦ ((validPathPosterior_ne_zero_iff p κ hκ hZ z).mp hz).1,
      vsdObjective_validPathPosterior p κ hκ hκ_pos⟩, ?_⟩
  rintro q ⟨hsupp, hval⟩
  exact (vsdObjective_eq_log_marginalValidity_iff p κ hκ hκ_pos hsupp).mp hval

/-- Theorem 3 / Appendix Theorem*, Part 1 (`thm:variational_identity2`,
`thm:variational_identity22`, `eq:variational_identity_step_thm`): step-level EM variational
identity relating `ℒ_VSD^{(t)}(q)` to `log Z_{θ,t} - D_KL(q ‖ p_{θ,t}(· | x, ρ = 1))`. -/
theorem stepVsdObjective_eq_log_marginalValidity_sub_klDiv {ℓ : ℕ} {V : Type*} [Fintype V]
    [MeasurableSpace (Fin ℓ → V)] [DiscreteMeasurableSpace (Fin ℓ → V)]
    (p q_t : AutoregressiveLaw ℓ V) (hκ_pos : ∀ z, 0 < pathValidityProb p q_t z)
    (q : PMF (Fin ℓ → V)) :
    stepVsdObjective p q_t q =
      Real.log (marginalValidity p.seqPMF (pathValidityProb p q_t)) -
        (klDiv q.toMeasure
          (validPathPosterior p.seqPMF (pathValidityProb p q_t)
            (pathValidityProb_nonneg p q_t)
            (marginalValidity_pos p.seqPMF (pathValidityProb_nonneg p q_t)
              (fun z _ ↦ hκ_pos z))).toMeasure).toReal :=
  vsdObjective_eq_log_marginalValidity_sub_klDiv p.seqPMF (pathValidityProb p q_t)
    (pathValidityProb_nonneg p q_t) (fun z _ ↦ hκ_pos z)
    (fun z _ ↦ (seqPMF_ne_zero_of_pathValidityProb_pos (hκ_pos z)).1)

/-- Theorem 3 / Appendix Theorem*, Part 2a (`thm:variational_identity2`,
`thm:variational_identity22`, `eq:opt_value_step_thm`): the global maximum of the step-level VSD
surrogate over all path distributions `q` equals `log Z_{θ,t}(x)`. -/
theorem isGreatest_stepVsdObjective {ℓ : ℕ} {V : Type*} [Fintype V]
    [MeasurableSpace (Fin ℓ → V)] [DiscreteMeasurableSpace (Fin ℓ → V)]
    (p q_t : AutoregressiveLaw ℓ V) (hκ_pos : ∀ z, 0 < pathValidityProb p q_t z) :
    IsGreatest (Set.range (stepVsdObjective p q_t))
      (Real.log (marginalValidity p.seqPMF (pathValidityProb p q_t))) := by
  refine ⟨⟨validPathPosterior p.seqPMF (pathValidityProb p q_t) (pathValidityProb_nonneg p q_t)
      (marginalValidity_pos p.seqPMF (pathValidityProb_nonneg p q_t) (fun z _ ↦ hκ_pos z)),
    vsdObjective_validPathPosterior p.seqPMF (pathValidityProb p q_t)
      (pathValidityProb_nonneg p q_t) (fun z _ ↦ hκ_pos z)⟩, ?_⟩
  rintro _ ⟨q, rfl⟩
  exact vsdObjective_le_log_marginalValidity p.seqPMF (pathValidityProb p q_t)
    (pathValidityProb_nonneg p q_t) (fun z _ ↦ hκ_pos z)
    (fun z _ ↦ (seqPMF_ne_zero_of_pathValidityProb_pos (hκ_pos z)).1)

/-- Theorem 3 / Appendix Theorem*, Part 2b (`thm:variational_identity2`,
`thm:variational_identity22`, `eq:step_opt_qstar_main`, `eq:unique_argmax_step_thm`): a path
distribution `q` attains `log Z_{θ,t}(x)` if and only if it equals the step-level valid-path
posterior `p_{θ,t}(· | x, ρ = 1)`. -/
theorem stepVsdObjective_eq_log_marginalValidity_iff {ℓ : ℕ} {V : Type*} [Fintype V]
    [MeasurableSpace (Fin ℓ → V)] [DiscreteMeasurableSpace (Fin ℓ → V)]
    (p q_t : AutoregressiveLaw ℓ V) (hκ_pos : ∀ z, 0 < pathValidityProb p q_t z)
    (q : PMF (Fin ℓ → V)) :
    stepVsdObjective p q_t q =
      Real.log (marginalValidity p.seqPMF (pathValidityProb p q_t)) ↔
        q = validPathPosterior p.seqPMF (pathValidityProb p q_t)
          (pathValidityProb_nonneg p q_t)
          (marginalValidity_pos p.seqPMF (pathValidityProb_nonneg p q_t)
            (fun z _ ↦ hκ_pos z)) :=
  vsdObjective_eq_log_marginalValidity_iff p.seqPMF (pathValidityProb p q_t)
    (pathValidityProb_nonneg p q_t) (fun z _ ↦ hκ_pos z)
    (fun z _ ↦ (seqPMF_ne_zero_of_pathValidityProb_pos (hκ_pos z)).1)

/-- Theorem 3 / Appendix Theorem* (`thm:variational_identity2`, `thm:variational_identity22`):
there exists a unique global maximizer of the step-level VSD surrogate `ℒ_VSD^{(t)}`, namely the
step-level valid-path posterior. -/
theorem existsUnique_maximizer_stepVsdObjective {ℓ : ℕ} {V : Type*} [Fintype V]
    [MeasurableSpace (Fin ℓ → V)] [DiscreteMeasurableSpace (Fin ℓ → V)]
    (p q_t : AutoregressiveLaw ℓ V) (hκ_pos : ∀ z, 0 < pathValidityProb p q_t z) :
    ∃! q : PMF (Fin ℓ → V),
      ∀ q' : PMF (Fin ℓ → V), stepVsdObjective p q_t q' ≤ stepVsdObjective p q_t q := by
  set hZ := marginalValidity_pos p.seqPMF (pathValidityProb_nonneg p q_t) (fun z _ ↦ hκ_pos z)
  set pPost := validPathPosterior p.seqPMF (pathValidityProb p q_t)
    (pathValidityProb_nonneg p q_t) hZ
  have hmax := isGreatest_stepVsdObjective p q_t hκ_pos
  have hpPost_val :
      stepVsdObjective p q_t pPost =
        Real.log (marginalValidity p.seqPMF (pathValidityProb p q_t)) :=
    (stepVsdObjective_eq_log_marginalValidity_iff p q_t hκ_pos pPost).mpr rfl
  refine ⟨pPost, fun q' ↦ ?_, fun q hq ↦ ?_⟩
  · rw [hpPost_val]
    exact hmax.2 ⟨q', rfl⟩
  · have hle : stepVsdObjective p q_t q ≤
        Real.log (marginalValidity p.seqPMF (pathValidityProb p q_t)) :=
      hmax.2 ⟨q, rfl⟩
    have hge : Real.log (marginalValidity p.seqPMF (pathValidityProb p q_t)) ≤
        stepVsdObjective p q_t q := by
      rw [← hpPost_val]
      exact hq pPost
    exact (stepVsdObjective_eq_log_marginalValidity_iff p q_t hκ_pos q).mp (le_antisymm hle hge)

/-- Evaluation of the VSD objective at the KL-only minimizer `q_KL = p` (`sec/app.tex:313-332`):
since `D_KL(p ‖ p) = 0`, `ℒ_VSD(p; p, κ) = E_{z ~ p}[log κ(z)]`. -/
theorem vsdObjective_target_eq_expect_log {α : Type*} [Fintype α] [MeasurableSpace α]
    (p : PMF α) (κ : α → ℝ) :
    vsdObjective p p κ = ∑ z : α, (p z).toReal * Real.log (κ z) := by
  change (∑ z : α, (p z).toReal * Real.log (κ z)) - (klDiv p.toMeasure p.toMeasure).toReal = _
  rw [klDiv_self, ENNReal.toReal_zero, sub_zero]

private theorem log_le_sub_one_of_pos_aux {x : ℝ} (hx : 0 < x) : Real.log x ≤ x - 1 := by
  rw [Real.log_le_iff_le_exp hx]
  have h := Real.add_one_le_exp (x - 1)
  linarith

private theorem log_lt_sub_one_of_pos_ne_one_aux {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) :
    Real.log x < x - 1 := by
  rw [Real.log_lt_iff_lt_exp hx]
  have h := Real.add_one_lt_exp (sub_ne_zero.mpr hx1)
  linarith

private theorem sum_pmf_mul_div_sub_one_eq_zero {α : Type*} [Fintype α]
    (p : PMF α) (κ : α → ℝ) (hZ : 0 < marginalValidity p κ) :
    ∑ z : α, (p z).toReal * (κ z / marginalValidity p κ - 1) = 0 := by
  calc
    ∑ z : α, (p z).toReal * (κ z / marginalValidity p κ - 1)
      = ∑ z : α, ((p z).toReal * κ z / marginalValidity p κ - (p z).toReal) := by
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        ring
    _ = (∑ z : α, (p z).toReal * κ z) / marginalValidity p κ - ∑ z : α, (p z).toReal := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_div]
    _ = marginalValidity p κ / marginalValidity p κ - 1 := by
        rw [PMF.sum_toReal_eq_one p]
        rfl
    _ = 0 := by
        rw [div_self hZ.ne', sub_self]

/-- Finite Jensen inequality for `log` (`sec/app.tex:291-305`):
`E_{z ~ p}[log κ(z)] ≤ log E_{z ~ p}[κ(z)]`. -/
theorem expect_log_le_log_marginalValidity {α : Type*} [Fintype α]
    (p : PMF α) (κ : α → ℝ) (hκ : ∀ z, 0 ≤ κ z) (hκ_pos : ∀ z, p z ≠ 0 → 0 < κ z) :
    ∑ z : α, (p z).toReal * Real.log (κ z) ≤ Real.log (marginalValidity p κ) := by
  set Z : ℝ := marginalValidity p κ
  have hZ : 0 < Z := marginalValidity_pos p hκ hκ_pos
  have hlogZ : Real.log Z = ∑ z : α, (p z).toReal * Real.log Z := by
    rw [← Finset.sum_mul, PMF.sum_toReal_eq_one p, one_mul]
  have hdiff :
      (∑ z : α, (p z).toReal * Real.log (κ z)) - Real.log Z ≤
        ∑ z : α, (p z).toReal * (κ z / Z - 1) := by
    rw [hlogZ, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    by_cases hp : p z = 0
    · simp [hp]
    · have hκz : 0 < κ z := hκ_pos z hp
      have hterm : Real.log (κ z) - Real.log Z ≤ κ z / Z - 1 := by
        rw [← Real.log_div hκz.ne' hZ.ne']
        exact log_le_sub_one_of_pos_aux (div_pos hκz hZ)
      have hmul := mul_le_mul_of_nonneg_left hterm (ENNReal.toReal_nonneg (a := p z))
      linarith
  have hzero := sum_pmf_mul_div_sub_one_eq_zero p κ hZ
  linarith

/-- Strict finite Jensen inequality for `log` (`sec/app.tex:306-307`): whenever `κ` is non-constant
on the support of `p`, `E_{z ~ p}[log κ(z)] < log E_{z ~ p}[κ(z)]`. -/
theorem expect_log_lt_log_marginalValidity_of_nonconstant {α : Type*} [Fintype α]
    (p : PMF α) (κ : α → ℝ) (hκ : ∀ z, 0 ≤ κ z) (hκ_pos : ∀ z, p z ≠ 0 → 0 < κ z)
    (hnc : ∃ z₁ z₂ : α, p z₁ ≠ 0 ∧ p z₂ ≠ 0 ∧ κ z₁ ≠ κ z₂) :
    ∑ z : α, (p z).toReal * Real.log (κ z) < Real.log (marginalValidity p κ) := by
  set Z : ℝ := marginalValidity p κ
  have hZ : 0 < Z := marginalValidity_pos p hκ hκ_pos
  obtain ⟨z₁, z₂, hp₁, hp₂, hne⟩ := hnc
  have hex : ∃ z₀ : α, p z₀ ≠ 0 ∧ κ z₀ ≠ Z := by
    by_cases h1 : κ z₁ = Z
    · exact ⟨z₂, hp₂, fun h2 ↦ hne (h1.trans h2.symm)⟩
    · exact ⟨z₁, hp₁, h1⟩
  obtain ⟨z₀, hp₀, hκ₀_ne⟩ := hex
  have hlogZ : Real.log Z = ∑ z : α, (p z).toReal * Real.log Z := by
    rw [← Finset.sum_mul, PMF.sum_toReal_eq_one p, one_mul]
  have hdiff :
      (∑ z : α, (p z).toReal * Real.log (κ z)) - Real.log Z <
        ∑ z : α, (p z).toReal * (κ z / Z - 1) := by
    rw [hlogZ, ← Finset.sum_sub_distrib]
    refine Finset.sum_lt_sum (fun z _ ↦ ?_) ⟨z₀, Finset.mem_univ z₀, ?_⟩
    · by_cases hp : p z = 0
      · simp [hp]
      · have hκz : 0 < κ z := hκ_pos z hp
        have hterm : Real.log (κ z) - Real.log Z ≤ κ z / Z - 1 := by
          rw [← Real.log_div hκz.ne' hZ.ne']
          exact log_le_sub_one_of_pos_aux (div_pos hκz hZ)
        have hmul := mul_le_mul_of_nonneg_left hterm (ENNReal.toReal_nonneg (a := p z))
        linarith
    · have hκ₀ : 0 < κ z₀ := hκ_pos z₀ hp₀
      have hdiv_ne : κ z₀ / Z ≠ 1 := fun h1 ↦ hκ₀_ne ((div_eq_one_iff_eq hZ.ne').mp h1)
      have hterm : Real.log (κ z₀) - Real.log Z < κ z₀ / Z - 1 := by
        rw [← Real.log_div hκ₀.ne' hZ.ne']
        exact log_lt_sub_one_of_pos_ne_one_aux (div_pos hκ₀ hZ) hdiv_ne
      have hp₀_pos : 0 < (p z₀).toReal := ENNReal.toReal_pos hp₀ (PMF.apply_ne_top p z₀)
      have hmul := mul_lt_mul_of_pos_left hterm hp₀_pos
      linarith
  have hzero := sum_pmf_mul_div_sub_one_eq_zero p κ hZ
  linarith

/-- Theorem 2 (`thm:better_than_kl_only`, `sec/method.tex:185-226`, `sec/app.tex:279-365`,
`eq:ELBO_gap_main`, `eq:A_bound_gap_main`): any VSD maximizer `qStar` supported inside `supp(p)`
attains `log Z(p, κ)` and strictly improves upon both the VSD objective and the resulting
accepted-length lower bound of the KL-only minimizer `q_KL = p` whenever `κ` is non-constant on
`supp(p)`. -/
theorem better_than_kl_only {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α]
    (p : PMF α) (κ : α → ℝ) (hκ : ∀ z, 0 ≤ κ z) (hκ_pos : ∀ z, p z ≠ 0 → 0 < κ z)
    (qStar : PMF α) (hqStar_supp : ∀ z, qStar z ≠ 0 → p z ≠ 0)
    (hqStar_max : ∀ q : PMF α, (∀ z, q z ≠ 0 → p z ≠ 0) →
      vsdObjective p q κ ≤ vsdObjective p qStar κ)
    (ℓ : ℕ) :
    vsdObjective p qStar κ = Real.log (marginalValidity p κ) ∧
      vsdObjective p p κ = ∑ z : α, (p z).toReal * Real.log (κ z) ∧
      vsdObjective p p κ ≤ vsdObjective p qStar κ ∧
      ((∃ z₁ z₂ : α, p z₁ ≠ 0 ∧ p z₂ ≠ 0 ∧ κ z₁ ≠ κ z₂) →
        vsdObjective p p κ < vsdObjective p qStar κ) ∧
      (ℓ : ℝ) * Real.exp (vsdObjective p p κ) ≤ (ℓ : ℝ) * Real.exp (vsdObjective p qStar κ) ∧
      (0 < ℓ → (∃ z₁ z₂ : α, p z₁ ≠ 0 ∧ p z₂ ≠ 0 ∧ κ z₁ ≠ κ z₂) →
        (ℓ : ℝ) * Real.exp (vsdObjective p p κ) <
          (ℓ : ℝ) * Real.exp (vsdObjective p qStar κ)) := by
  set hZ : 0 < marginalValidity p κ := marginalValidity_pos p hκ hκ_pos
  have hstar : vsdObjective p qStar κ = Real.log (marginalValidity p κ) := by
    refine le_antisymm (vsdObjective_le_log_marginalValidity p κ hκ hκ_pos hqStar_supp) ?_
    rw [← vsdObjective_validPathPosterior p κ hκ hκ_pos]
    exact hqStar_max (validPathPosterior p κ hκ hZ)
      (fun z hz ↦ ((validPathPosterior_ne_zero_iff p κ hκ hZ z).mp hz).1)
  have htarget : vsdObjective p p κ = ∑ z : α, (p z).toReal * Real.log (κ z) :=
    vsdObjective_target_eq_expect_log p κ
  have hle : vsdObjective p p κ ≤ vsdObjective p qStar κ := by
    rw [hstar, htarget]
    exact expect_log_le_log_marginalValidity p κ hκ hκ_pos
  have hlt :
      (∃ z₁ z₂ : α, p z₁ ≠ 0 ∧ p z₂ ≠ 0 ∧ κ z₁ ≠ κ z₂) →
        vsdObjective p p κ < vsdObjective p qStar κ := by
    intro hnc
    rw [hstar, htarget]
    exact expect_log_lt_log_marginalValidity_of_nonconstant p κ hκ hκ_pos hnc
  refine ⟨hstar, htarget, hle, hlt, ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (Nat.cast_nonneg ℓ)
  · intro hℓ hnc
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (hlt hnc)) (Nat.cast_pos.mpr hℓ)

/-- Step-level autoregressive specialization of Theorem 2 (`thm:better_than_kl_only`): for target
and E-step draft autoregressive laws `p, q_t` with strictly positive path validity `κ_t`, any
maximizer `qStar` of `stepVsdObjective p q_t` beats the KL-only minimizer `p.seqPMF` (strictly
whenever `pathValidityProb p q_t` is non-constant). -/
theorem step_better_than_kl_only {ℓ : ℕ} {V : Type*} [Fintype V]
    [MeasurableSpace (Fin ℓ → V)] [DiscreteMeasurableSpace (Fin ℓ → V)]
    (p q_t : AutoregressiveLaw ℓ V) (hκ_pos : ∀ z, 0 < pathValidityProb p q_t z)
    (qStar : PMF (Fin ℓ → V))
    (hqStar_max : ∀ q : PMF (Fin ℓ → V),
      stepVsdObjective p q_t q ≤ stepVsdObjective p q_t qStar) :
    stepVsdObjective p q_t qStar =
        Real.log (marginalValidity p.seqPMF (pathValidityProb p q_t)) ∧
      stepVsdObjective p q_t p.seqPMF =
        ∑ z : Fin ℓ → V, (p.seqPMF z).toReal * Real.log (pathValidityProb p q_t z) ∧
      stepVsdObjective p q_t p.seqPMF ≤ stepVsdObjective p q_t qStar ∧
      ((∃ z₁ z₂ : Fin ℓ → V, pathValidityProb p q_t z₁ ≠ pathValidityProb p q_t z₂) →
        stepVsdObjective p q_t p.seqPMF < stepVsdObjective p q_t qStar) ∧
      (ℓ : ℝ) * Real.exp (stepVsdObjective p q_t p.seqPMF) ≤
        (ℓ : ℝ) * Real.exp (stepVsdObjective p q_t qStar) ∧
      (0 < ℓ →
        (∃ z₁ z₂ : Fin ℓ → V, pathValidityProb p q_t z₁ ≠ pathValidityProb p q_t z₂) →
        (ℓ : ℝ) * Real.exp (stepVsdObjective p q_t p.seqPMF) <
          (ℓ : ℝ) * Real.exp (stepVsdObjective p q_t qStar)) := by
  have hp_pos : ∀ z, p.seqPMF z ≠ 0 :=
    fun z ↦ (seqPMF_ne_zero_of_pathValidityProb_pos (hκ_pos z)).1
  have h := better_than_kl_only p.seqPMF (pathValidityProb p q_t)
    (pathValidityProb_nonneg p q_t) (fun z _ ↦ hκ_pos z)
    qStar (fun z _ ↦ hp_pos z) (fun q _ ↦ hqStar_max q) ℓ
  refine ⟨h.1, h.2.1, h.2.2.1, ?_, h.2.2.2.2.1, ?_⟩
  · rintro ⟨z₁, z₂, hne⟩
    exact h.2.2.2.1 ⟨z₁, z₂, hp_pos z₁, hp_pos z₂, hne⟩
  · rintro hℓ ⟨z₁, z₂, hne⟩
    exact h.2.2.2.2.2 hℓ ⟨z₁, z₂, hp_pos z₁, hp_pos z₂, hne⟩

/-- Realization of the unique step-level valid-path posterior maximizer by an autoregressive law
via sequential disintegration (`AutoregressiveLaw.ofPMF`). -/
theorem exists_autoregressiveLaw_maximizer_stepVsdObjective {ℓ : ℕ} {V : Type*}
    [Fintype V] [Nonempty V] [MeasurableSpace (Fin ℓ → V)] [DiscreteMeasurableSpace (Fin ℓ → V)]
    (p q_t : AutoregressiveLaw ℓ V) (hκ_pos : ∀ z, 0 < pathValidityProb p q_t z) :
    ∃ qStar : AutoregressiveLaw ℓ V,
      qStar.seqPMF =
        validPathPosterior p.seqPMF (pathValidityProb p q_t)
          (pathValidityProb_nonneg p q_t)
          (marginalValidity_pos p.seqPMF (pathValidityProb_nonneg p q_t)
            (fun z _ ↦ hκ_pos z)) ∧
      ∀ q : AutoregressiveLaw ℓ V,
        stepVsdObjective p q_t q.seqPMF ≤ stepVsdObjective p q_t qStar.seqPMF := by
  set hZ := marginalValidity_pos p.seqPMF (pathValidityProb_nonneg p q_t) (fun z _ ↦ hκ_pos z)
  set pPost := validPathPosterior p.seqPMF (pathValidityProb p q_t)
    (pathValidityProb_nonneg p q_t) hZ
  refine ⟨AutoregressiveLaw.ofPMF pPost, AutoregressiveLaw.seqPMF_ofPMF pPost, fun q ↦ ?_⟩
  rw [AutoregressiveLaw.seqPMF_ofPMF pPost,
    (stepVsdObjective_eq_log_marginalValidity_iff p q_t hκ_pos pPost).mpr rfl]
  exact (isGreatest_stepVsdObjective p q_t hκ_pos).2 ⟨q.seqPMF, rfl⟩

/-- Zero-characterization of the self-evaluated VSD objective: when `pathValidityProb p q` is
positive on the support of `q.seqPMF`, `selfVsdObjective p q = 0` if and only if `q` and `p`
induce the same sequence distribution. -/
theorem selfVsdObjective_eq_zero_iff {ℓ : ℕ} {V : Type*} [Fintype V]
    [MeasurableSpace (Fin ℓ → V)] [DiscreteMeasurableSpace (Fin ℓ → V)]
    (p q : AutoregressiveLaw ℓ V)
    (hκ : ∀ z, q.seqPMF z ≠ 0 → 0 < pathValidityProb p q z) :
    selfVsdObjective p q = 0 ↔ q.seqPMF = p.seqPMF := by
  constructor
  · intro h0
    change (∑ z : Fin ℓ → V, (q.seqPMF z).toReal * Real.log (pathValidityProb p q z)) -
        (klDiv q.seqPMF.toMeasure p.seqPMF.toMeasure).toReal = 0 at h0
    have hsum_le :
        ∑ z : Fin ℓ → V, (q.seqPMF z).toReal * Real.log (pathValidityProb p q z) ≤ 0 :=
      Finset.sum_nonpos fun z _ ↦ mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg
        (Real.log_nonpos (pathValidityProb_nonneg p q z) (pathValidityProb_le_one p q z))
    have hkl_nonneg : 0 ≤ (klDiv q.seqPMF.toMeasure p.seqPMF.toMeasure).toReal :=
      ENNReal.toReal_nonneg
    have hkl_zero : (klDiv q.seqPMF.toMeasure p.seqPMF.toMeasure).toReal = 0 := by linarith
    have hsupp : ∀ z, q.seqPMF z ≠ 0 → p.seqPMF z ≠ 0 :=
      fun z hqz ↦ (seqPMF_ne_zero_of_pathValidityProb_pos (hκ z hqz)).1
    exact (klDiv_pmf_eq_zero_iff hsupp).mp hkl_zero
  · intro hq
    classical
    change (∑ z : Fin ℓ → V, (q.seqPMF z).toReal * Real.log (pathValidityProb p q z)) -
        (klDiv q.seqPMF.toMeasure p.seqPMF.toMeasure).toReal = 0
    have hsum :
        ∑ z : Fin ℓ → V, (q.seqPMF z).toReal * Real.log (pathValidityProb p q z) = 0 := by
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hqz : q.seqPMF z = 0
      · simp [hqz]
      · have hpz : p.seqPMF z ≠ 0 := hq ▸ hqz
        have hκ1 : pathValidityProb p q z = 1 := by
          refine Finset.prod_eq_one fun i _ ↦ ?_
          have : Nonempty V := ⟨z i⟩
          have hq_pref : q.prefixMass i (prefixTake i z) ≠ 0 := by
            rw [← q.sum_seqPMF_filter_prefixTake_eq i (prefixTake i z)]
            intro hzero
            exact hqz ((Finset.sum_eq_zero_iff.mp hzero) z (by simp))
          have hp_pref : p.prefixMass i (prefixTake i z) ≠ 0 := by
            rw [← p.sum_seqPMF_filter_prefixTake_eq i (prefixTake i z)]
            intro hzero
            exact hpz ((Finset.sum_eq_zero_iff.mp hzero) z (by simp))
          have hstep_eq : q.step i (prefixTake i z) = p.step i (prefixTake i z) := by
            rw [← AutoregressiveLaw.ofPMF_seqPMF_step_eq q i (prefixTake i z) hq_pref,
              hq, AutoregressiveLaw.ofPMF_seqPMF_step_eq p i (prefixTake i z) hp_pref]
          have hp_step : p.step i (prefixTake i z) (z i) ≠ 0 := by
            rw [AutoregressiveLaw.seqPMF_apply] at hpz
            exact Finset.prod_ne_zero_iff.mp hpz i (Finset.mem_univ i)
          have htok : tokenAcceptProb p q z i = tokenAcceptProb p p z i := by
            change min 1 ((p.step i (prefixTake i z) (z i)).toReal /
                (q.step i (prefixTake i z) (z i)).toReal) =
              min 1 ((p.step i (prefixTake i z) (z i)).toReal /
                (p.step i (prefixTake i z) (z i)).toReal)
            rw [hstep_eq]
          rw [htok, tokenAcceptProb_self hp_step]
        rw [hκ1, Real.log_one, mul_zero]
    rw [hsum, hq, klDiv_self, ENNReal.toReal_zero, sub_zero]

private noncomputable def biasedBoolPMF : PMF Bool :=
  PMF.ofFintype
    (fun b : Bool ↦ if b then ENNReal.ofReal (3 / 4) else ENNReal.ofReal (1 / 4))
    (by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num)

private theorem biasedBoolPMF_ne_zero (b : Bool) : biasedBoolPMF b ≠ 0 := by
  unfold biasedBoolPMF
  cases b <;> simp [PMF.ofFintype_apply]

private theorem biasedBoolPMF_toReal_true : (biasedBoolPMF true).toReal = 3 / 4 := by
  unfold biasedBoolPMF
  simp only [PMF.ofFintype_apply, ↓reduceIte]
  exact ENNReal.toReal_ofReal (by norm_num)

private theorem biasedBoolPMF_toReal_false : (biasedBoolPMF false).toReal = 1 / 4 := by
  unfold biasedBoolPMF
  simp only [PMF.ofFintype_apply, Bool.false_eq_true, ↓reduceIte]
  exact ENNReal.toReal_ofReal (by norm_num)

private noncomputable def witnessTarget : AutoregressiveLaw 2 Bool :=
  AutoregressiveLaw.const biasedBoolPMF

private noncomputable def witnessDraft : AutoregressiveLaw 2 Bool :=
  uniformBoolLaw 2

private theorem uniformBool_toReal (b : Bool) : (PMF.uniformFintype Bool b).toReal = 1 / 2 := by
  rw [PMF.uniformFintype_apply]
  norm_num

private theorem witnessTarget_seqPMF_toReal_const_true :
    (witnessTarget.seqPMF (fun _ : Fin 2 ↦ true)).toReal = 9 / 16 := by
  rw [AutoregressiveLaw.seqPMF_apply, Fin.prod_univ_two]
  simp only [witnessTarget, AutoregressiveLaw.const_step, ENNReal.toReal_mul,
    biasedBoolPMF_toReal_true]
  norm_num

private theorem witnessDraft_seqPMF_toReal_const_true :
    (witnessDraft.seqPMF (fun _ : Fin 2 ↦ true)).toReal = 1 / 4 := by
  rw [AutoregressiveLaw.seqPMF_apply, Fin.prod_univ_two]
  simp only [witnessDraft, uniformBoolLaw_step, ENNReal.toReal_mul, uniformBool_toReal]
  norm_num

private theorem witness_pathValidityProb_const_true :
    pathValidityProb witnessTarget witnessDraft (fun _ : Fin 2 ↦ true) = 1 := by
  change (∏ i : Fin 2, min 1
    ((witnessTarget.step i (prefixTake i (fun _ : Fin 2 ↦ true)) true).toReal /
      (witnessDraft.step i (prefixTake i (fun _ : Fin 2 ↦ true)) true).toReal)) = 1
  rw [Fin.prod_univ_two]
  simp only [witnessTarget, witnessDraft, AutoregressiveLaw.const_step, uniformBoolLaw_step,
    biasedBoolPMF_toReal_true, uniformBool_toReal]
  norm_num

private theorem witness_pathValidityProb_const_false :
    pathValidityProb witnessTarget witnessDraft (fun _ : Fin 2 ↦ false) = 1 / 4 := by
  change (∏ i : Fin 2, min 1
    ((witnessTarget.step i (prefixTake i (fun _ : Fin 2 ↦ false)) false).toReal /
      (witnessDraft.step i (prefixTake i (fun _ : Fin 2 ↦ false)) false).toReal)) = 1 / 4
  rw [Fin.prod_univ_two]
  simp only [witnessTarget, witnessDraft, AutoregressiveLaw.const_step, uniformBoolLaw_step,
    biasedBoolPMF_toReal_false, uniformBool_toReal]
  norm_num

/-- Unconditional non-degenerate witness on `Fin 2 → Bool` simultaneously inhabiting full step
support, strict non-constancy of path validity, strict advantage of the valid-path posterior
maximizer over both target and draft laws, strict negativity of the self-evaluated VSD objective
away from the target, and the accepted-length lower bound. -/
theorem exists_nondegenerate_vsd_witness :
    ∃ (p q_t : AutoregressiveLaw 2 Bool),
      HasFullStepSupport p ∧ HasFullStepSupport q_t ∧
      (∀ z, 0 < pathValidityProb p q_t z) ∧
      p.seqPMF ≠ q_t.seqPMF ∧
      (∃ z₁ z₂ : Fin 2 → Bool, pathValidityProb p q_t z₁ ≠ pathValidityProb p q_t z₂) ∧
      (∃ qStar : PMF (Fin 2 → Bool),
        qStar ≠ p.seqPMF ∧ qStar ≠ q_t.seqPMF ∧
        (∀ q : PMF (Fin 2 → Bool), stepVsdObjective p q_t q ≤ stepVsdObjective p q_t qStar) ∧
        stepVsdObjective p q_t p.seqPMF < stepVsdObjective p q_t qStar ∧
        (2 : ℝ) * Real.exp (stepVsdObjective p q_t p.seqPMF) <
          (2 : ℝ) * Real.exp (stepVsdObjective p q_t qStar)) ∧
      selfVsdObjective p q_t < 0 ∧
      selfVsdObjective p p = 0 ∧
      (2 : ℝ) * Real.exp (selfVsdObjective p q_t) ≤ expectedAcceptedLength p q_t := by
  refine ⟨witnessTarget, witnessDraft, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i w v
    exact biasedBoolPMF_ne_zero v
  · intro i w v
    simp [witnessDraft, uniformBoolLaw_step, PMF.uniformFintype_apply]
  · exact pathValidityProb_pos_of_fullStepSupport
      (fun _ _ v ↦ biasedBoolPMF_ne_zero v)
      (fun _ _ v ↦ by simp [witnessDraft, uniformBoolLaw_step, PMF.uniformFintype_apply])
  · intro heq
    have hval : (witnessTarget.seqPMF (fun _ : Fin 2 ↦ true)).toReal =
        (witnessDraft.seqPMF (fun _ : Fin 2 ↦ true)).toReal := by
      rw [heq]
    rw [witnessTarget_seqPMF_toReal_const_true, witnessDraft_seqPMF_toReal_const_true] at hval
    norm_num at hval
  · refine ⟨fun _ ↦ true, fun _ ↦ false, ?_⟩
    rw [witness_pathValidityProb_const_true, witness_pathValidityProb_const_false]
    norm_num
  · have hκ_pos : ∀ z, 0 < pathValidityProb witnessTarget witnessDraft z :=
      pathValidityProb_pos_of_fullStepSupport
        (fun _ _ v ↦ biasedBoolPMF_ne_zero v)
        (fun _ _ v ↦ by simp [witnessDraft, uniformBoolLaw_step, PMF.uniformFintype_apply])
    set hZ := marginalValidity_pos witnessTarget.seqPMF
      (pathValidityProb_nonneg witnessTarget witnessDraft) (fun z _ ↦ hκ_pos z)
    set qStar := validPathPosterior witnessTarget.seqPMF
      (pathValidityProb witnessTarget witnessDraft)
      (pathValidityProb_nonneg witnessTarget witnessDraft) hZ
    have hmax : ∀ q : PMF (Fin 2 → Bool),
        stepVsdObjective witnessTarget witnessDraft q ≤
          stepVsdObjective witnessTarget witnessDraft qStar := by
      intro q
      rw [(stepVsdObjective_eq_log_marginalValidity_iff witnessTarget witnessDraft hκ_pos
        qStar).mpr rfl]
      exact (isGreatest_stepVsdObjective witnessTarget witnessDraft hκ_pos).2 ⟨q, rfl⟩
    have hnc : ∃ z₁ z₂ : Fin 2 → Bool,
        pathValidityProb witnessTarget witnessDraft z₁ ≠
          pathValidityProb witnessTarget witnessDraft z₂ := by
      refine ⟨fun _ ↦ true, fun _ ↦ false, ?_⟩
      rw [witness_pathValidityProb_const_true, witness_pathValidityProb_const_false]
      norm_num
    have hbetter := step_better_than_kl_only witnessTarget witnessDraft hκ_pos qStar hmax
    have hlt_obj : stepVsdObjective witnessTarget witnessDraft witnessTarget.seqPMF <
        stepVsdObjective witnessTarget witnessDraft qStar := hbetter.2.2.2.1 hnc
    have hlt_exp :
        (2 : ℝ) * Real.exp (stepVsdObjective witnessTarget witnessDraft witnessTarget.seqPMF) <
          (2 : ℝ) * Real.exp (stepVsdObjective witnessTarget witnessDraft qStar) := by
      simpa using hbetter.2.2.2.2.2 (by norm_num) hnc
    have hne_p : qStar ≠ witnessTarget.seqPMF := by
      intro hEq
      rw [hEq] at hlt_obj
      exact lt_irrefl _ hlt_obj
    have hZ_le_one :
        marginalValidity witnessTarget.seqPMF (pathValidityProb witnessTarget witnessDraft) ≤
          1 := by
      calc
        marginalValidity witnessTarget.seqPMF (pathValidityProb witnessTarget witnessDraft)
            ≤ ∑ z : Fin 2 → Bool, (witnessTarget.seqPMF z).toReal * 1 :=
              Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
                (pathValidityProb_le_one witnessTarget witnessDraft z) ENNReal.toReal_nonneg
        _ = 1 := by
              simp only [mul_one]
              exact PMF.sum_toReal_eq_one witnessTarget.seqPMF
    have hne_q : qStar ≠ witnessDraft.seqPMF := by
      intro hEq
      have hval : (qStar (fun _ : Fin 2 ↦ true)).toReal =
          (witnessDraft.seqPMF (fun _ : Fin 2 ↦ true)).toReal := by
        rw [hEq]
      rw [validPathPosterior_apply_toReal, witnessTarget_seqPMF_toReal_const_true,
        witness_pathValidityProb_const_true, witnessDraft_seqPMF_toReal_const_true, mul_one] at hval
      have hge : (9 / 16 : ℝ) ≤
          (9 / 16 : ℝ) /
            marginalValidity witnessTarget.seqPMF
              (pathValidityProb witnessTarget witnessDraft) := by
        rw [le_div_iff₀ hZ]
        linarith
      linarith
    exact ⟨qStar, hne_p, hne_q, hmax, hlt_obj, hlt_exp⟩
  · have hκ_pos : ∀ z, 0 < pathValidityProb witnessTarget witnessDraft z :=
      pathValidityProb_pos_of_fullStepSupport
        (fun _ _ v ↦ biasedBoolPMF_ne_zero v)
        (fun _ _ v ↦ by simp [witnessDraft, uniformBoolLaw_step, PMF.uniformFintype_apply])
    refine lt_of_le_of_ne (selfVsdObjective_le_zero witnessTarget witnessDraft) ?_
    intro h0
    have hEq := (selfVsdObjective_eq_zero_iff witnessTarget witnessDraft
      (fun z _ ↦ hκ_pos z)).mp h0
    have hval : (witnessDraft.seqPMF (fun _ : Fin 2 ↦ true)).toReal =
        (witnessTarget.seqPMF (fun _ : Fin 2 ↦ true)).toReal := by
      rw [hEq]
    rw [witnessTarget_seqPMF_toReal_const_true, witnessDraft_seqPMF_toReal_const_true] at hval
    norm_num at hval
  · exact selfVsdObjective_self_eq_zero witnessTarget
  · have hκ_pos : ∀ z, 0 < pathValidityProb witnessTarget witnessDraft z :=
      pathValidityProb_pos_of_fullStepSupport
        (fun _ _ v ↦ biasedBoolPMF_ne_zero v)
        (fun _ _ v ↦ by simp [witnessDraft, uniformBoolLaw_step, PMF.uniformFintype_apply])
    simpa using expectedAcceptedLength_ge_mul_exp_selfVsdObjective witnessTarget witnessDraft
      (fun z _ ↦ hκ_pos z)

/-! ### Unconditional Extended-Real Optimality -/

/-- Unconditional ELBO inequality for `vsdObjectiveEReal`: holds for every candidate `q` with no
support restriction on `q`. -/
theorem vsdObjectiveEReal_le_log_marginalValidity {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α]
    (p : PMF α) (κ : α → ℝ) (hκ : ∀ z, 0 ≤ κ z) (hκ_pos : ∀ z, p z ≠ 0 → 0 < κ z)
    (q : PMF α) :
    vsdObjectiveEReal p q κ ≤ (Real.log (marginalValidity p κ) : EReal) := by
  by_cases hdom : vsdEffectiveDomain p q κ
  · rw [vsdObjectiveEReal_eq_coe_of_mem hdom]
    exact EReal.coe_le_coe_iff.mpr (vsdObjective_le_log_marginalValidity p κ hκ hκ_pos hdom.1)
  · rw [vsdObjectiveEReal_eq_bot_of_not_mem hdom]
    exact bot_le

/-- Unconditional characterization of equality in the extended-real fixed-`κ` ELBO: no support
hypothesis on `q` is needed. -/
theorem vsdObjectiveEReal_eq_log_marginalValidity_iff {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α]
    (p : PMF α) (κ : α → ℝ) (hκ : ∀ z, 0 ≤ κ z) (hκ_pos : ∀ z, p z ≠ 0 → 0 < κ z)
    (q : PMF α) :
    vsdObjectiveEReal p q κ = (Real.log (marginalValidity p κ) : EReal) ↔
      q = validPathPosterior p κ hκ (marginalValidity_pos p hκ hκ_pos) := by
  set hZ : 0 < marginalValidity p κ := marginalValidity_pos p hκ hκ_pos
  constructor
  · intro heq
    by_cases hdom : vsdEffectiveDomain p q κ
    · rw [vsdObjectiveEReal_eq_coe_of_mem hdom, EReal.coe_eq_coe_iff] at heq
      exact (vsdObjective_eq_log_marginalValidity_iff p κ hκ hκ_pos hdom.1).mp heq
    · rw [vsdObjectiveEReal_eq_bot_of_not_mem hdom] at heq
      exact absurd heq (EReal.bot_ne_coe _)
  · rintro rfl
    have hdom : vsdEffectiveDomain p (validPathPosterior p κ hκ hZ) κ :=
      ⟨fun z hz ↦ ((validPathPosterior_ne_zero_iff p κ hκ hZ z).mp hz).1,
        fun z hz ↦ ((validPathPosterior_ne_zero_iff p κ hκ hZ z).mp hz).2⟩
    rw [vsdObjectiveEReal_eq_coe_of_mem hdom, vsdObjective_validPathPosterior p κ hκ hκ_pos]

/-- Unconditional non-positivity of `selfVsdObjectiveEReal`. -/
theorem selfVsdObjectiveEReal_le_zero {ℓ : ℕ} {V : Type*} [Fintype V]
    [MeasurableSpace (Fin ℓ → V)] (p q : AutoregressiveLaw ℓ V) :
    selfVsdObjectiveEReal p q ≤ (0 : EReal) := by
  by_cases hdom : vsdEffectiveDomain p.seqPMF q.seqPMF (pathValidityProb p q)
  · rw [selfVsdObjectiveEReal_eq_coe_of_mem hdom]
    exact EReal.coe_le_coe_iff.mpr (selfVsdObjective_le_zero p q)
  · rw [selfVsdObjectiveEReal_eq_bot_of_not_mem hdom]
    exact bot_le

/-- The target law achieves `selfVsdObjectiveEReal p p = 0`. -/
theorem selfVsdObjectiveEReal_self_eq_zero {ℓ : ℕ} {V : Type*} [Fintype V]
    [MeasurableSpace (Fin ℓ → V)] (p : AutoregressiveLaw ℓ V) :
    selfVsdObjectiveEReal p p = (0 : EReal) := by
  have hdom : vsdEffectiveDomain p.seqPMF p.seqPMF (pathValidityProb p p) :=
    ⟨fun _ h ↦ h, fun z hz ↦ pathValidityProb_pos_of_seqPMF_ne_zero hz hz⟩
  rw [selfVsdObjectiveEReal_eq_coe_of_mem hdom, selfVsdObjective_self_eq_zero p]
  rfl

/-- Unconditional unique optimality of `selfVsdObjectiveEReal`: equals `0` iff `q.seqPMF = p.seqPMF`
with no extra positivity assumption on `pathValidityProb`. -/
theorem selfVsdObjectiveEReal_eq_zero_iff {ℓ : ℕ} {V : Type*} [Fintype V]
    [MeasurableSpace (Fin ℓ → V)] [DiscreteMeasurableSpace (Fin ℓ → V)]
    (p q : AutoregressiveLaw ℓ V) :
    selfVsdObjectiveEReal p q = (0 : EReal) ↔ q.seqPMF = p.seqPMF := by
  constructor
  · intro h0
    by_cases hdom : vsdEffectiveDomain p.seqPMF q.seqPMF (pathValidityProb p q)
    · rw [selfVsdObjectiveEReal_eq_coe_of_mem hdom] at h0
      exact (selfVsdObjective_eq_zero_iff p q hdom.2).mp (EReal.coe_eq_coe_iff.mp h0)
    · rw [selfVsdObjectiveEReal_eq_bot_of_not_mem hdom] at h0
      exact absurd h0 (EReal.bot_ne_coe 0)
  · intro heq
    have hdom : vsdEffectiveDomain p.seqPMF q.seqPMF (pathValidityProb p q) :=
      ⟨fun z hz ↦ heq ▸ hz,
        fun z hz ↦ pathValidityProb_pos_of_seqPMF_ne_zero (heq ▸ hz) hz⟩
    rw [selfVsdObjectiveEReal_eq_coe_of_mem hdom]
    exact congrArg (fun r : ℝ ↦ (r : EReal))
      ((selfVsdObjective_eq_zero_iff p q hdom.2).mpr heq)

end Papers.arxiv_2602_05774

end
