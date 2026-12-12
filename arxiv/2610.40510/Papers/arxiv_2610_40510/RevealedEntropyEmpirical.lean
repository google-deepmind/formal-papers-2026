module
/- Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0). -/

public import Papers.arxiv_2610_40510.RevealedEntropyVertexInc
public import Papers.arxiv_2610_40510.RevealedEntropyVar

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Revealed Entropy — Empirical Cavity Law, Finite Pinning Bridge, and Cavity Functional

Foundational Step 3 infrastructure for **Lemma 4.20 (`lem:revealed-entropy-bound`)** in
Appendix E.3 of Chen–Wang–Zhang, *Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold* (arXiv:2610.40510v2):

1. `EmpiricalCavityLaw`: `empSimplexMeasure` and its single/product/`Pi` integral identities,
   linearized uniform continuity of `x ↦ x log x`, `pinnedSiteMarginal`, and pointwise TV error
   bounds for `edgeCondMean`, `vertexCondMeanRev`, and `vertexCondMeanUnrev`.
2. `FinitePinningAndBarycenter`: bridge from `lemma_E4_finite_pinning_bernoulli` to
   `plantedPartialMeasure`, amplification to `unmatchedTuples`, and `L¹` barycenter convergence
   via the `pinnedPMF` tower property and `unmatched_spin_marginal_l1_le`.
3. `CavityIncrementFunctional`: continuity, uniform boundedness, and variational upper bound on
   `CavityMessageDist π` via `vertex_pinning_entropy_bound`.
-/

open scoped BigOperators Finset ENNReal
open MeasureTheory ProbabilityTheory Filter Topology

public section

namespace Papers.arxiv_2610_40510

/-! ### 1. Empirical Cavity Law on `Simplex Ω` and TV Comparison -/

section EmpiricalCavityLaw

/-- Empirical probability measure on `Simplex Ω` supported uniformly on `{f e | e ∈ S}`. -/
@[expose] noncomputable def empSimplexMeasure {α Ω : Type*} [Fintype Ω]
    (S : Finset α) (hS : S.Nonempty) (f : α → Simplex Ω) : ProbabilityMeasure (Simplex Ω) :=
  ⟨ENNReal.ofReal ((#S : ℝ)⁻¹) • ∑ e ∈ S, Measure.dirac (f e), ⟨by
    have hsum : ∀ T : Finset α, (∑ e ∈ T, Measure.dirac (f e)) Set.univ = (#T : ℝ≥0∞) := by
      classical
      intro T
      refine Finset.induction_on T (by simp) fun a s ha ih => ?_
      rw [Finset.sum_insert ha, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.indicator_univ, Pi.one_apply, ih, Finset.card_insert_of_notMem ha, Nat.cast_add,
        Nat.cast_one, add_comm]
    rw [FunLike.coe_smul, Pi.smul_apply, hsum S, smul_eq_mul]
    have hpos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr hS.card_pos
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]⟩⟩

theorem empSimplexMeasure_integral {α Ω : Type*} [Fintype Ω]
    (S : Finset α) (hS : S.Nonempty) (f : α → Simplex Ω)
    {φ : Simplex Ω → ℝ} (hφ : Continuous φ) :
    ∫ μ, φ μ ∂(empSimplexMeasure S hS f : Measure (Simplex Ω)) =
      (#S : ℝ)⁻¹ * ∑ e ∈ S, φ (f e) := by
  classical
  have hpos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hdirac_int : ∀ e : α, Integrable φ (Measure.dirac (f e)) :=
    fun e => integrable_dirac (by simp)
  have hint_sum : ∀ T : Finset α,
      ∫ μ, φ μ ∂(∑ e ∈ T, Measure.dirac (f e)) = ∑ e ∈ T, φ (f e) := by
    intro T
    refine Finset.induction_on T (by simp) fun a s ha ih => ?_
    have hs_int : Integrable φ (∑ e ∈ s, Measure.dirac (f e)) := by
      refine Finset.induction_on s (by simp) fun b u hb ihu => ?_
      rw [Finset.sum_insert hb]
      exact (hdirac_int b).add_measure ihu
    rw [Finset.sum_insert ha, integral_add_measure (hdirac_int a) hs_int,
      integral_dirac' φ (f a) hφ.stronglyMeasurable, ih, Finset.sum_insert ha]
  change ∫ μ, φ μ ∂(ENNReal.ofReal ((#S : ℝ)⁻¹) • ∑ e ∈ S, Measure.dirac (f e)) = _
  rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le), smul_eq_mul,
    hint_sum S]

theorem empSimplexMeasure_integral_prod {α Ω : Type*} [Fintype α] [DecidableEq α] [Fintype Ω]
    (S : Finset α) (hS : S.Nonempty) (f : α → Simplex Ω)
    {Ψ : Simplex Ω × Simplex Ω → ℝ} (hΨ : Continuous Ψ) :
    ∫ p, Ψ p ∂(((empSimplexMeasure S hS f : Measure (Simplex Ω))).prod
        (empSimplexMeasure S hS f : Measure (Simplex Ω))) =
      ((#S : ℝ) ^ 2)⁻¹ *
        ∑ e ∈ Finset.univ.filter (fun e : Fin 2 → α => ∀ i, e i ∈ S), Ψ (f (e 0), f (e 1)) := by
  let ν : Measure (Simplex Ω) := (empSimplexMeasure S hS f : Measure (Simplex Ω))
  have hint : Integrable Ψ (ν.prod ν) :=
    hΨ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_prod Ψ hint]
  have hinner : ∀ μ₁ : Simplex Ω,
      ∫ μ₂, Ψ (μ₁, μ₂) ∂ν = (#S : ℝ)⁻¹ * ∑ e₂ ∈ S, Ψ (μ₁, f e₂) := fun μ₁ =>
    empSimplexMeasure_integral S hS f (hΨ.comp (continuous_const.prodMk continuous_id))
  simp_rw [hinner]
  have houter_cont : Continuous (fun μ₁ : Simplex Ω => (#S : ℝ)⁻¹ * ∑ e₂ ∈ S, Ψ (μ₁, f e₂)) :=
    continuous_const.mul (continuous_finsetSum _ fun e₂ _ =>
      hΨ.comp (continuous_id.prodMk continuous_const))
  have hsq_inv : (#S : ℝ)⁻¹ * (#S : ℝ)⁻¹ = ((#S : ℝ) ^ 2)⁻¹ := by rw [sq, mul_inv]
  rw [empSimplexMeasure_integral S hS f houter_cont, ← Finset.mul_sum, ← mul_assoc, hsq_inv,
    ← Finset.sum_product']
  congr 1
  refine Finset.sum_bij (fun p _ => ![p.1, p.2])
    (fun p hp => by
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by fin_cases i <;> assumption⟩)
    (fun p1 _ p2 _ h => Prod.ext (congrFun h 0) (congrFun h 1))
    (fun e he => ⟨(e 0, e 1),
      Finset.mem_product.mpr ⟨(Finset.mem_filter.mp he).2 0, (Finset.mem_filter.mp he).2 1⟩,
      funext fun i => by fin_cases i <;> rfl⟩)
    (fun _ _ => rfl)

theorem empSimplexMeasure_integral_pi {α Ω : Type*} [Fintype α] [DecidableEq α] [Fintype Ω]
    (S : Finset α) (hS : S.Nonempty) (f : α → Simplex Ω) :
    ∀ (k : ℕ) {Φ : (Fin k → Simplex Ω) → ℝ}, Continuous Φ →
      ∫ μ : Fin k → Simplex Ω, Φ μ
        ∂Measure.pi (fun _ : Fin k => (empSimplexMeasure S hS f : Measure (Simplex Ω))) =
      ((#S : ℝ) ^ k)⁻¹ *
        ∑ e ∈ Finset.univ.filter (fun e : Fin k → α => ∀ i, e i ∈ S),
          Φ (fun i => f (e i)) := by
  let ν : Measure (Simplex Ω) := (empSimplexMeasure S hS f : Measure (Simplex Ω))
  intro k
  induction k with
  | zero =>
    intro Φ _
    have hconst : Φ = fun _ => Φ Fin.elim0 := funext fun μ => congrArg Φ (Subsingleton.elim μ _)
    rw [hconst, integral_const, probReal_univ, one_smul]
    have hfilt : Finset.univ.filter (fun e : Fin 0 → α => ∀ i, e i ∈ S) = {Fin.elim0} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun _ => Subsingleton.elim e Fin.elim0, fun _ i => Fin.elim0 i⟩
    rw [hfilt, Finset.sum_singleton]
    simp
  | succ k ih =>
    intro Φ hΦ
    let e_pi : (Fin (k + 1) → Simplex Ω) ≃ᵐ Simplex Ω × (Fin k → Simplex Ω) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Simplex Ω) 0
    have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (k + 1) => ν) (0 : Fin (k + 1))).symm
    have hsymm_cont : Continuous e_pi.symm := by
      refine continuous_pi fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · exact continuous_fst
      · exact (continuous_apply j).comp continuous_snd
    have hcomp_cont : Continuous (fun p : Simplex Ω × (Fin k → Simplex Ω) => Φ (e_pi.symm p)) :=
      hΦ.comp hsymm_cont
    rw [← hmp.integral_comp' Φ,
      MeasureTheory.integral_prod _ (hcomp_cont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
    have hinner : ∀ x : Simplex Ω,
        ∫ y : Fin k → Simplex Ω, Φ (e_pi.symm (x, y)) ∂Measure.pi (fun _ : Fin k => ν) =
        ((#S : ℝ) ^ k)⁻¹ * ∑ e' ∈ Finset.univ.filter (fun e' : Fin k → α => ∀ i, e' i ∈ S),
          Φ (e_pi.symm (x, fun i => f (e' i))) := fun x =>
      ih (hcomp_cont.comp (continuous_const.prodMk continuous_id))
    simp_rw [hinner]
    have houter_cont : Continuous (fun x : Simplex Ω =>
        ((#S : ℝ) ^ k)⁻¹ * ∑ e' ∈ Finset.univ.filter (fun e' : Fin k → α => ∀ i, e' i ∈ S),
          Φ (e_pi.symm (x, fun i => f (e' i)))) :=
      continuous_const.mul (continuous_finsetSum _ fun e' _ =>
        hcomp_cont.comp (continuous_id.prodMk continuous_const))
    have hpow_inv : (#S : ℝ)⁻¹ * ((#S : ℝ) ^ k)⁻¹ = ((#S : ℝ) ^ (k + 1))⁻¹ := by
      rw [pow_succ, mul_inv, mul_comm]
    rw [empSimplexMeasure_integral S hS f houter_cont, ← Finset.mul_sum, ← mul_assoc, hpow_inv,
      ← Finset.sum_product']
    congr 1
    refine Finset.sum_bij (fun p _ => Fin.cons p.1 p.2)
      (fun p hp => by
        rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i =>
          Fin.cases h1 (fun j => (Finset.mem_filter.mp h2).2 j) i⟩)
      (fun p1 _ p2 _ h => Prod.ext (by simpa using congrFun h 0)
        (funext fun j => by simpa using congrFun h j.succ))
      (fun e he => ⟨(e 0, fun j => e j.succ),
        Finset.mem_product.mpr ⟨(Finset.mem_filter.mp he).2 0,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => (Finset.mem_filter.mp he).2 j.succ⟩⟩,
        funext fun i => Fin.cases rfl (fun _ => rfl) i⟩)
      (fun p _ => congrArg Φ (funext fun i => Fin.cases rfl (fun _ => rfl) i))

theorem mul_log_uniform_linear {B ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ x y : ℝ, 0 ≤ x → x ≤ B → 0 ≤ y → y ≤ B →
      |x * Real.log x - y * Real.log y| ≤ ε + K * |x - y| := by
  have huc := (isCompact_Icc (a := (0 : ℝ)) (b := B)).uniformContinuousOn_of_continuous
    (Continuous.continuousOn Real.continuous_mul_log)
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  refine ⟨2 * (1 + B ^ 2) / δ, by positivity, fun x y hx0 hxB hy0 hyB => ?_⟩
  by_cases hlt : |x - y| < δ
  · have h1 := hdist x ⟨hx0, hxB⟩ y ⟨hy0, hyB⟩ (by rwa [Real.dist_eq])
    rw [Real.dist_eq] at h1
    have hnn : 0 ≤ 2 * (1 + B ^ 2) / δ * |x - y| := by positivity
    linarith only [h1, hnn]
  · push Not at hlt
    have hbx := abs_mul_log_le hx0 hxB
    have hby := abs_mul_log_le hy0 hyB
    have htri := abs_sub (x * Real.log x) (y * Real.log y)
    have hmul : 2 * (1 + B ^ 2) ≤ 2 * (1 + B ^ 2) / δ * |x - y| := by
      calc 2 * (1 + B ^ 2) = 2 * (1 + B ^ 2) / δ * δ := by field_simp [hδ.ne']
        _ ≤ 2 * (1 + B ^ 2) / δ * |x - y| := mul_le_mul_of_nonneg_left hlt (by positivity)
    linarith only [htri, hbx, hby, hmul, hε]

theorem isSpinPMF_pinnedGibbsProb {d n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t)
    (g : RegPairing d n) (σ : Fin n → Ω) (ξ : Fin n → Bool) :
    IsSpinPMF (pinnedGibbsProb bk g t σ ξ) :=
  ⟨fun ς => pinnedGibbsProb_nonneg hk g σ ξ ς, pinnedGibbsProb_sum_eq_one hk g σ ξ⟩

/-- Single-site marginal of the pinned Gibbs measure `pinnedGibbsProb bk g t σ ξ` as an element of
`Simplex Ω`. -/
@[expose] noncomputable def pinnedSiteMarginal {d n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t)
    (g : RegPairing d n) (σ : Fin n → Ω) (ξ : Fin n → Bool) (v : Fin n) : Simplex Ω :=
  ⟨marginal1 (pinnedGibbsProb bk g t σ ξ) v,
    (isPMF_marginal1 (isSpinPMF_pinnedGibbsProb hk g σ ξ) v).1,
    (isPMF_marginal1 (isSpinPMF_pinnedGibbsProb hk g σ ξ) v).2⟩

theorem abs_edgeCondMean_sub_cavityEdgeFactor_le {d n : ℕ} {Ω : Type*} [Fintype Ω]
    [DecidableEq Ω] {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t)
    (g : RegPairing d n) (σ : Fin n → Ω) (ξ : Fin n → Bool) (e : Fin 2 → RegHalfEdge d n) :
    let ν := pinnedGibbsProb bk g t σ ξ
    let vs : Fin 2 → Fin n := fun i => (e i).1
    |edgeCondMean bk g t σ ξ e -
      cavityEdgeFactor bk t (pinnedSiteMarginal hk g σ ξ (e 0).1)
        (pinnedSiteMarginal hk g σ ξ (e 1).1)| ≤
      2 * kernelMax bk t * tvDist (marginalK ν vs) (prodMarginal1 ν vs) := by
  intro ν vs
  have h1 : edgeCondMean bk g t σ ξ e =
      ∑ as : Fin 2 → Ω, marginalK ν vs as * (bk.M (t : ℂ) (as 0) (as 1)).re := by
    unfold edgeCondMean
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun ς : Fin n → Ω => fun i : Fin 2 => ς (vs i)) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun as _ => ?_
    have hfilt : Finset.univ.filter (fun ς : Fin n → Ω => (fun i => ς (vs i)) = as) =
        Finset.univ.filter (fun ς : Fin n → Ω => ∀ i : Fin 2, ς (vs i) = as i) := by
      ext ς; simp [funext_iff]
    rw [hfilt, marginalK, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ς hς => by
      have h0 := (Finset.mem_filter.mp hς).2 0
      have h1' := (Finset.mem_filter.mp hς).2 1
      dsimp only [vs] at h0 h1'
      rw [h0, h1']
  have h2 : cavityEdgeFactor bk t (pinnedSiteMarginal hk g σ ξ (e 0).1)
        (pinnedSiteMarginal hk g σ ξ (e 1).1) =
      ∑ as : Fin 2 → Ω, prodMarginal1 ν vs as * (bk.M (t : ℂ) (as 0) (as 1)).re := by
    unfold cavityEdgeFactor
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_bij (fun p _ => ![p.1, p.2]) (fun _ _ => Finset.mem_univ _)
      (fun p1 _ p2 _ h => Prod.ext (congrFun h 0) (congrFun h 1))
      (fun as _ => ⟨(as 0, as 1), Finset.mem_univ _, funext fun i => by fin_cases i <;> rfl⟩)
      (fun p _ => by
        simp only [prodMarginal1, Fin.prod_univ_two, pinnedSiteMarginal, vs, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring)
  rw [h1, h2, ← Finset.sum_sub_distrib, tvDist]
  calc |∑ as : Fin 2 → Ω, (marginalK ν vs as * (bk.M (t : ℂ) (as 0) (as 1)).re -
          prodMarginal1 ν vs as * (bk.M (t : ℂ) (as 0) (as 1)).re)|
      ≤ ∑ as : Fin 2 → Ω, |marginalK ν vs as - prodMarginal1 ν vs as| * kernelMax bk t := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun as _ => ?_)
        rw [← sub_mul, abs_mul, abs_of_nonneg (hk.M_nonneg _ _)]
        exact mul_le_mul_of_nonneg_left (M_re_le_kernelMax hk _ _) (abs_nonneg _)
    _ = 2 * kernelMax bk t * ((1 / 2 : ℝ) * ∑ as : Fin 2 → Ω,
          |marginalK ν vs as - prodMarginal1 ν vs as|) := by rw [← Finset.sum_mul]; ring

theorem abs_vertexCondMeanRev_sub_prod_le {d n l : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t)
    (g : RegPairing d n) (σ : Fin n → Ω) (ξ : Fin n → Bool) (e : Fin l → RegHalfEdge d n)
    (a : Ω) :
    let ν := pinnedGibbsProb bk g t σ ξ
    let vs : Fin l → Fin n := fun i => (e i).1
    |vertexCondMeanRev bk g t σ ξ 0 l e a -
      ∏ i : Fin l, ∑ b : Ω, (bk.M (t : ℂ) a b).re * (pinnedSiteMarginal hk g σ ξ (e i).1).1 b| ≤
      2 * kernelMax bk t ^ l * tvDist (marginalK ν vs) (prodMarginal1 ν vs) := by
  intro ν vs
  have h1 : vertexCondMeanRev bk g t σ ξ 0 l e a =
      ∑ as : Fin l → Ω, marginalK ν vs as * ∏ i : Fin l, (bk.M (t : ℂ) a (as i)).re := by
    unfold vertexCondMeanRev vertexWeight
    simp only [pow_zero, one_mul]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun ς : Fin n → Ω => fun i : Fin l => ς (vs i)) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun as _ => ?_
    have hfilt : Finset.univ.filter (fun ς : Fin n → Ω => (fun i => ς (vs i)) = as) =
        Finset.univ.filter (fun ς : Fin n → Ω => ∀ i : Fin l, ς (vs i) = as i) := by
      ext ς; simp [funext_iff]
    rw [hfilt, marginalK, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ς hς => by
      congr 1; exact Finset.prod_congr rfl fun i _ => by rw [(Finset.mem_filter.mp hς).2 i]
  have h2 : ∏ i : Fin l, ∑ b : Ω, (bk.M (t : ℂ) a b).re *
        (pinnedSiteMarginal hk g σ ξ (e i).1).1 b =
      ∑ as : Fin l → Ω, prodMarginal1 ν vs as * ∏ i : Fin l, (bk.M (t : ℂ) a (as i)).re := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun as _ => ?_
    simp only [prodMarginal1, pinnedSiteMarginal, vs, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => mul_comm _ _
  rw [h1, h2, ← Finset.sum_sub_distrib, tvDist]
  calc |∑ as : Fin l → Ω, (marginalK ν vs as * (∏ i : Fin l, (bk.M (t : ℂ) a (as i)).re) -
          prodMarginal1 ν vs as * (∏ i : Fin l, (bk.M (t : ℂ) a (as i)).re))|
      ≤ ∑ as : Fin l → Ω, |marginalK ν vs as - prodMarginal1 ν vs as| * kernelMax bk t ^ l := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun as _ => ?_)
        have hp_nn : 0 ≤ ∏ i : Fin l, (bk.M (t : ℂ) a (as i)).re :=
          Finset.prod_nonneg fun i _ => hk.M_nonneg _ _
        have hp_le : ∏ i : Fin l, (bk.M (t : ℂ) a (as i)).re ≤ kernelMax bk t ^ l := by
          calc ∏ i : Fin l, (bk.M (t : ℂ) a (as i)).re
              ≤ ∏ _i : Fin l, kernelMax bk t :=
                Finset.prod_le_prod₀ (fun i _ => hk.M_nonneg _ _)
                  (fun i _ => M_re_le_kernelMax hk _ _)
            _ = kernelMax bk t ^ l := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [← sub_mul, abs_mul, abs_of_nonneg hp_nn]
        exact mul_le_mul_of_nonneg_left hp_le (abs_nonneg _)
    _ = 2 * kernelMax bk t ^ l * ((1 / 2 : ℝ) * ∑ as : Fin l → Ω,
          |marginalK ν vs as - prodMarginal1 ν vs as|) := by rw [← Finset.sum_mul]; ring

theorem abs_vertexCondMeanUnrev_sub_cavityVertexFactor_le {d n l : ℕ} {Ω : Type*} [Fintype Ω]
    [DecidableEq Ω] {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t)
    (g : RegPairing d n) (σ : Fin n → Ω) (ξ : Fin n → Bool) (e : Fin l → RegHalfEdge d n) :
    let ν := pinnedGibbsProb bk g t σ ξ
    let vs : Fin l → Fin n := fun i => (e i).1
    |vertexCondMeanUnrev bk g t σ ξ 0 l e -
      cavityVertexFactor bk l t (fun i => pinnedSiteMarginal hk g σ ξ (e i).1)| ≤
      2 * kernelMax bk t ^ l * tvDist (marginalK ν vs) (prodMarginal1 ν vs) := by
  intro ν vs
  unfold vertexCondMeanUnrev cavityVertexFactor
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ a : Ω, (bk.π (t : ℂ) a).re *
          (2 * kernelMax bk t ^ l * tvDist (marginalK ν vs) (prodMarginal1 ν vs)) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (hk.π_nonneg a)]
        exact mul_le_mul_of_nonneg_left (abs_vertexCondMeanRev_sub_prod_le hk g σ ξ e a)
          (hk.π_nonneg a)
    _ = _ := by rw [← Finset.sum_mul, hk.π_sum, one_mul]

end EmpiricalCavityLaw

/-! ### 2. Finite Pinning on `plantedPartialMeasure` and Barycenter Convergence -/

section FinitePinningAndBarycenter

theorem pinnedGibbsProb_eq_pinnedPMF {d n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t)
    {g : RegPairing d n} {σ : Fin n → Ω} (hσ : 0 < partialConfigWeight bk g t σ)
    (ξ : Fin n → Bool) :
    pinnedGibbsProb bk g t σ ξ =
      pinnedPMF (partialGibbsProb bk g t) (Finset.univ.filter fun v => ξ v = true) σ := by
  have hZ : 0 < partialPartitionFn bk g t := hk.partialPartitionFn_pos g
  have hZp : 0 < pinnedPartitionFn bk g t σ ξ := pinnedPartitionFn_pos_of_pos hk hσ ξ
  set U : Finset (Fin n) := Finset.univ.filter fun v => ξ v = true
  have hpp : pinningProb (partialGibbsProb bk g t) U σ =
      pinnedPartitionFn bk g t σ ξ / partialPartitionFn bk g t := by
    unfold pinningProb pinningEvent pinnedPartitionFn
    have hfilt : (Finset.univ.filter fun ς : Fin n → Ω => ∀ v ∈ U, ς v = σ v) =
        Finset.univ.filter fun ς : Fin n → Ω => ∀ v : Fin n, ξ v = true → ς v = σ v := by
      ext ς; simp [U]
    rw [hfilt, Finset.sum_div]
    refine Finset.sum_congr rfl fun ς _ => by simp only [partialGibbsProb, hZ.ne', ↓reduceIte]
  have hpp_pos : 0 < pinningProb (partialGibbsProb bk g t) U σ := by
    rw [hpp]; exact div_pos hZp hZ
  funext ς
  simp only [pinnedGibbsProb, pinnedPMF, hZp.ne', hpp_pos.ne', ↓reduceIte]
  have hiff : (∀ v : Fin n, ξ v = true → ς v = σ v) ↔ (∀ v ∈ U, ς v = σ v) := by
    simp [U]
  simp only [hiff]
  split_ifs with hmatch
  · simp only [partialGibbsProb, hZ.ne', ↓reduceIte, hpp]
    field_simp [hZ.ne', hZp.ne']
  · rfl

private lemma bernoulliSubsetProb_eq_bool_prod {n : ℕ} (s : ℝ) (U : Finset (Fin n)) :
    bernoulliSubsetProb s U = ∏ i : Fin n, if decide (i ∈ U) = true then s else 1 - s := by
  unfold bernoulliSubsetProb
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i ∈ U)]
  have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin n => i ∈ U),
      (if decide (i ∈ U) = true then s else 1 - s) = s ^ #U := by
    have hfu : Finset.univ.filter (fun i : Fin n => i ∈ U) = U := by ext i; simp
    rw [hfu]
    calc _ = ∏ _i ∈ U, s := Finset.prod_congr rfl fun i hi => by simp [hi]
      _ = s ^ #U := by rw [Finset.prod_const]
  have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i ∈ U),
      (if decide (i ∈ U) = true then s else 1 - s) = (1 - s) ^ (n - #U) := by
    have hcard : #(Finset.univ.filter (fun i : Fin n => ¬ i ∈ U)) = n - #U := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun i => i ∈ U)
      have hfu : Finset.univ.filter (fun i : Fin n => i ∈ U) = U := by ext i; simp
      rw [hfu, Finset.card_univ, Fintype.card_fin] at htot; omega
    calc _ = ∏ _i ∈ Finset.univ.filter (fun i : Fin n => ¬ i ∈ U), (1 - s) :=
          Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
      _ = (1 - s) ^ (n - #U) := by rw [Finset.prod_const, hcard]
  rw [h1, h2]

private lemma expectedBernoulliPinnedKPointTV_eq_bool_sum {d n k : ℕ} {Ω : Type*} [Fintype Ω]
    [DecidableEq Ω] {bk : BetheKernel Ω} {t s : ℝ} (hk : SafeBetheKernel bk t)
    (g : RegPairing d n) :
    expectedBernoulliPinnedKPointTV (partialGibbsProb bk g t) k s =
      ∑ η : Fin n → Bool, (∏ i : Fin n, if η i = true then s else 1 - s) *
        ∑ σ : Fin n → Ω, partialGibbsProb bk g t σ *
          avgKPointTV (pinnedGibbsProb bk g t σ η) k := by
  have hZ : 0 < partialPartitionFn bk g t := hk.partialPartitionFn_pos g
  unfold expectedBernoulliPinnedKPointTV expectedPinnedKPointTV
  refine Finset.sum_bij (fun U _ i => decide (i ∈ U)) (fun _ _ => Finset.mem_univ _)
    (fun U1 _ U2 _ h => Finset.ext fun i => decide_eq_decide.mp (congrFun h i))
    (fun η _ => ⟨Finset.univ.filter fun i => η i = true, Finset.mem_univ _,
      funext fun i => by cases h : η i <;> simp [h]⟩)
    (fun U _ => ?_)
  rw [bernoulliSubsetProb_eq_bool_prod s U]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun σ _ => ?_)
  by_cases hσ0 : partialConfigWeight bk g t σ = 0
  · simp [partialGibbsProb, hZ.ne', hσ0]
  · have hσp : 0 < partialConfigWeight bk g t σ :=
      lt_of_le_of_ne (hk.partialConfigWeight_nonneg g σ) (Ne.symm hσ0)
    have hfilt_eq : Finset.univ.filter (fun v : Fin n => decide (v ∈ U) = true) = U := by
      ext v; simp
    have hpmf : pinnedPMF (partialGibbsProb bk g t) U σ =
        pinnedGibbsProb bk g t σ (fun i => decide (i ∈ U)) := by
      rw [pinnedGibbsProb_eq_pinnedPMF hk hσp (fun i => decide (i ∈ U)), hfilt_eq]
    exact congrArg (partialGibbsProb bk g t σ * ·) (congrArg (fun ν => avgKPointTV ν k) hpmf)

theorem expected_avgKPointTV_plantedPartial_le {d n j k : ℕ} (hn : 1 ≤ n)
    (hj : 2 * j ≤ d * n) {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {bk : BetheKernel Ω} {t s : ℝ}
    (hk : SafeBetheKernel bk t) (hs0 : 0 < s) (hs1 : s < 1)
    (ha : 0 < partialFirstMoment d n j bk t) :
    ∫ x, avgKPointTV (pinnedGibbsProb bk x.1.1 t x.1.2 x.2) k
      ∂((plantedPartialMeasure d n j bk t).prod (revealMeasure n s)) ≤
      Real.sqrt (3 * (k : ℝ) * ((k : ℝ) - 1) * Real.log (Fintype.card Ω : ℝ) /
          (4 * Real.sqrt ((n : ℝ) * s * (1 - s)))) +
        (k : ℝ) * ((k : ℝ) - 1) / (2 * (n : ℝ)) := by
  have : Nonempty Ω := hk.nonempty
  have hcm_prob : IsProbabilityMeasure (cmPartialMeasure d n j) :=
    isProbabilityMeasure_cmPartialMeasure hj
  have hq_prob : IsProbabilityMeasure (plantedPartialMeasure d n j bk t) :=
    isProbabilityMeasure_plantedPartialMeasure hk.π_nonneg hk.M_nonneg ha
  have hber_prob : IsProbabilityMeasure (bernoulliBoolMeasure s) :=
    isProbabilityMeasure_bernoulliBoolMeasure hs0.le hs1.le
  let wG (g : RegPairing d n) : ℝ :=
    (cmPartialMeasure d n j).real {g} * partialPartitionFn bk g t / partialFirstMoment d n j bk t
  have hwG_nn : ∀ g, 0 ≤ wG g := fun g =>
    div_nonneg (mul_nonneg measureReal_nonneg (hk.partialPartitionFn_pos g).le) ha.le
  have hwG_sum : ∑ g : RegPairing d n, wG g = 1 := by
    simp only [wG, ← Finset.sum_div]
    have hint : (∑ g : RegPairing d n, (cmPartialMeasure d n j).real {g} *
        partialPartitionFn bk g t) = partialFirstMoment d n j bk t := by
      rw [partialFirstMoment, integral_fintype Integrable.of_finite]; rfl
    rw [hint, div_self ha.ne']
  have hrew : ∫ x, avgKPointTV (pinnedGibbsProb bk x.1.1 t x.1.2 x.2) k
        ∂((plantedPartialMeasure d n j bk t).prod (revealMeasure n s)) =
      ∑ g : RegPairing d n, wG g *
        expectedBernoulliPinnedKPointTV (partialGibbsProb bk g t) k s := by
    rw [revealMeasure, integral_prod_pi_eq_sum (plantedPartialMeasure d n j bk t)
      (fun _ : Fin n => bernoulliBoolMeasure s) _, Fintype.sum_prod_type]
    have hber : ∀ b : Bool, (bernoulliBoolMeasure s).real {b} = if b = true then s else 1 - s := by
      intro b; cases b
      · simp [bernoulliBoolMeasure_real_false hs1.le]
      · simp [bernoulliBoolMeasure_real_true hs0.le]
    simp_rw [hber]
    refine Finset.sum_congr rfl fun g _ => ?_
    have hZ : 0 < partialPartitionFn bk g t := hk.partialPartitionFn_pos g
    rw [expectedBernoulliPinnedKPointTV_eq_bool_sum hk g, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun η _ => ?_
    rw [plantedPartialMeasure_real_singleton hk.π_nonneg hk.M_nonneg ha]
    simp only [wG, partialGibbsProb, hZ.ne', ↓reduceIte]
    field_simp [hZ.ne', ha.ne']
  rw [hrew]
  have hspin : ∀ g : RegPairing d n, IsSpinPMF (partialGibbsProb bk g t) := fun g =>
    ⟨fun σ => by
        simp only [partialGibbsProb, (hk.partialPartitionFn_pos g).ne', ↓reduceIte]
        exact div_nonneg (hk.partialConfigWeight_nonneg g σ) (hk.partialPartitionFn_pos g).le,
      by
        simp only [partialGibbsProb, (hk.partialPartitionFn_pos g).ne', ↓reduceIte,
          ← Finset.sum_div]
        exact div_self (hk.partialPartitionFn_pos g).ne'⟩
  calc ∑ g : RegPairing d n, wG g * expectedBernoulliPinnedKPointTV (partialGibbsProb bk g t) k s
      ≤ ∑ g : RegPairing d n, wG g *
          (Real.sqrt (3 * (k : ℝ) * ((k : ℝ) - 1) * Real.log (Fintype.card Ω : ℝ) /
              (4 * Real.sqrt ((n : ℝ) * s * (1 - s)))) +
            (k : ℝ) * ((k : ℝ) - 1) / (2 * (n : ℝ))) :=
        Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left
          (lemma_E4_finite_pinning_bernoulli hn hs0 hs1 (hspin g)) (hwG_nn g)
    _ = _ := by rw [← Finset.sum_mul, hwG_sum, one_mul]

theorem unmatchedTuples_avg_tv_le {d n j k : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    {g : RegPairing d n} (hg : IsPartialPairingJ g j)
    (hhi : (2 * (j : ℝ)) / ((d * n : ℕ) : ℝ) ≤ 1 - θ₀)
    (hk_small : 2 * (k : ℝ) ≤ θ₀ * ((d * n : ℕ) : ℝ))
    (ν : (Fin n → Ω) → ℝ) :
    (#(unmatchedTuples g k) : ℝ)⁻¹ *
      ∑ e ∈ unmatchedTuples g k,
        tvDist (marginalK ν (fun i => (e i).1)) (prodMarginal1 ν (fun i => (e i).1)) ≤
      (2 / θ₀) ^ k * avgKPointTV ν k := by
  have hdn_pos : (0 : ℝ) < ((d * n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hd hn)
  have h2j_le : 2 * j ≤ d * n := by
    have h1 : 2 * (j : ℝ) ≤ (1 - θ₀) * ((d * n : ℕ) : ℝ) := (div_le_iff₀ hdn_pos).mp hhi
    have h2 : 2 * (j : ℝ) ≤ ((d * n : ℕ) : ℝ) := by nlinarith only [h1, hθ₀, hdn_pos]
    exact_mod_cast h2
  have hU_ge : θ₀ * ((d * n : ℕ) : ℝ) ≤ ((d * n - 2 * j : ℕ) : ℝ) := by
    have h1 : 2 * (j : ℝ) ≤ (1 - θ₀) * ((d * n : ℕ) : ℝ) := (div_le_iff₀ hdn_pos).mp hhi
    rw [Nat.cast_sub h2j_le]
    push_cast at h1 ⊢
    linarith only [h1]
  have hcard_u : #(unmatchedHalfEdges g) = d * n - 2 * j := card_unmatchedHalfEdges hg
  have hk_le_U : k ≤ d * n - 2 * j := by
    have : (k : ℝ) ≤ ((d * n - 2 * j : ℕ) : ℝ) := by linarith only [hk_small, hU_ge]
    exact_mod_cast this
  have hdesc_ge : (θ₀ / 2 * ((d * n : ℕ) : ℝ)) ^ k ≤ (#(unmatchedTuples g k) : ℝ) := by
    rw [card_unmatchedTuples, hcard_u]
    have hstep : ∀ m : ℕ, m ≤ k →
        (θ₀ / 2 * ((d * n : ℕ) : ℝ)) ^ m ≤ ((Nat.descFactorial (d * n - 2 * j) m : ℕ) : ℝ) := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [Nat.descFactorial_succ, Nat.cast_mul (d * n - 2 * j - m), pow_succ']
        have hfac : θ₀ / 2 * ((d * n : ℕ) : ℝ) ≤ ((d * n - 2 * j - m : ℕ) : ℝ) := by
          have hm_le : m ≤ d * n - 2 * j := by omega
          rw [Nat.cast_sub hm_le]
          have hm_k : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : m ≤ k)
          linarith only [hU_ge, hk_small, hm_k]
        exact mul_le_mul hfac (ih (by omega)) (by positivity) (Nat.cast_nonneg _)
    exact hstep k le_rfl
  have hcard_pos : (0 : ℝ) < (#(unmatchedTuples g k) : ℝ) :=
    lt_of_lt_of_le (by positivity) hdesc_ge
  have hfib_le : ∀ vs : Fin k → Fin n,
      #((unmatchedTuples g k).filter fun e => (fun i => (e i).1) = vs) ≤ d ^ k := fun vs => by
    have hinj : Set.InjOn (fun e : Fin k → RegHalfEdge d n => fun i => (e i).2)
        (((unmatchedTuples g k).filter fun e => (fun i => (e i).1) = vs) :
          Set (Fin k → RegHalfEdge d n)) := fun e₁ he₁ e₂ he₂ h => funext fun i => by
      have h1 : (e₁ i).1 = vs i := congrFun (Finset.mem_filter.mp he₁).2 i
      have h2 : (e₂ i).1 = vs i := congrFun (Finset.mem_filter.mp he₂).2 i
      have h2' : (e₁ i).2 = (e₂ i).2 := congrFun h i
      have h12 : (e₁ i).1 = (e₂ i).1 := h1.trans h2.symm
      rcases he1i : e₁ i with ⟨u, r⟩
      rcases he2i : e₂ i with ⟨v, s⟩
      rw [he1i, he2i] at h12 h2'
      dsimp only at h12 h2'
      subst h12; subst h2'; rfl
    calc #((unmatchedTuples g k).filter fun e => (fun i => (e i).1) = vs)
        = #(((unmatchedTuples g k).filter fun e => (fun i => (e i).1) = vs).image
            fun e i => (e i).2) := (Finset.card_image_of_injOn hinj).symm
      _ ≤ #(Finset.univ : Finset (Fin k → Fin d)) := Finset.card_le_univ _
      _ = d ^ k := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hsum_le : ∑ e ∈ unmatchedTuples g k,
        tvDist (marginalK ν (fun i => (e i).1)) (prodMarginal1 ν (fun i => (e i).1)) ≤
      ((d * n : ℕ) : ℝ) ^ k * avgKPointTV ν k := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
      (g := fun e : Fin k → RegHalfEdge d n => fun i => (e i).1) (fun _ _ => Finset.mem_univ _)]
    have htv_nn : ∀ vs : Fin k → Fin n, 0 ≤ tvDist (marginalK ν vs) (prodMarginal1 ν vs) :=
      fun vs => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    calc ∑ vs : Fin k → Fin n, ∑ e ∈ (unmatchedTuples g k).filter
            (fun e => (fun i => (e i).1) = vs),
            tvDist (marginalK ν (fun i => (e i).1)) (prodMarginal1 ν (fun i => (e i).1))
        = ∑ vs : Fin k → Fin n,
            (#((unmatchedTuples g k).filter fun e => (fun i => (e i).1) = vs) : ℝ) *
              tvDist (marginalK ν vs) (prodMarginal1 ν vs) :=
          Finset.sum_congr rfl fun vs _ => by
            rw [Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2],
              Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ vs : Fin k → Fin n, (d : ℝ) ^ k * tvDist (marginalK ν vs) (prodMarginal1 ν vs) :=
          Finset.sum_le_sum fun vs _ => mul_le_mul_of_nonneg_right
            (by exact_mod_cast hfib_le vs) (htv_nn vs)
      _ = ((d * n : ℕ) : ℝ) ^ k * avgKPointTV ν k := by
          rw [← Finset.mul_sum, avgKPointTV, Fintype.card_fin, Nat.cast_mul, mul_pow]
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
          field_simp [hn_pos.ne']
  have hinv_le : (#(unmatchedTuples g k) : ℝ)⁻¹ ≤ (θ₀ / 2 * ((d * n : ℕ) : ℝ))⁻¹ ^ k := by
    rw [inv_pow]
    exact inv_anti₀ (by positivity) hdesc_ge
  have havg_nn : 0 ≤ avgKPointTV ν k := by
    unfold avgKPointTV
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  calc (#(unmatchedTuples g k) : ℝ)⁻¹ *
        ∑ e ∈ unmatchedTuples g k,
          tvDist (marginalK ν (fun i => (e i).1)) (prodMarginal1 ν (fun i => (e i).1))
      ≤ ((θ₀ / 2 * ((d * n : ℕ) : ℝ))⁻¹ ^ k) * (((d * n : ℕ) : ℝ) ^ k * avgKPointTV ν k) :=
        mul_le_mul hinv_le hsum_le (Finset.sum_nonneg fun _ _ =>
          mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)) (by positivity)
    _ = (2 / θ₀) ^ k * avgKPointTV ν k := by
        rw [← mul_assoc, ← mul_pow]
        congr 1; congr 1; field_simp [hθ₀.ne', hdn_pos.ne']

theorem sum_pinnedGibbsProb_mul_eq {d n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t)
    (g : RegPairing d n) (η : Fin n → Bool) (f : (Fin n → Ω) → ℝ) :
    ∑ σ : Fin n → Ω, partialGibbsProb bk g t σ *
      ∑ ς : Fin n → Ω, pinnedGibbsProb bk g t σ η ς * f ς =
    ∑ ς : Fin n → Ω, partialGibbsProb bk g t ς * f ς := by
  have hZ : 0 < partialPartitionFn bk g t := hk.partialPartitionFn_pos g
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ς _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  by_cases hς0 : partialConfigWeight bk g t ς = 0
  · simp only [partialGibbsProb, hZ.ne', ↓reduceIte, hς0, zero_div]
    refine Finset.sum_eq_zero fun σ _ => ?_
    by_cases hZp0 : pinnedPartitionFn bk g t σ η = 0
    · have hσ0 : partialConfigWeight bk g t σ = 0 := by
        by_contra hne
        have hpos := pinnedPartitionFn_pos_of_pos hk
          (lt_of_le_of_ne (hk.partialConfigWeight_nonneg g σ) (Ne.symm hne)) η
        exact hpos.ne' hZp0
      simp [hσ0]
    · simp [pinnedGibbsProb, hZp0, hς0]
  · have hςp : 0 < partialConfigWeight bk g t ς :=
      lt_of_le_of_ne (hk.partialConfigWeight_nonneg g ς) (Ne.symm hς0)
    have hZp_ς : 0 < pinnedPartitionFn bk g t ς η := pinnedPartitionFn_pos_of_pos hk hςp η
    have hterm : ∀ σ : Fin n → Ω,
        partialGibbsProb bk g t σ * pinnedGibbsProb bk g t σ η ς =
          if ∀ v : Fin n, η v = true → ς v = σ v then
            partialConfigWeight bk g t σ *
              (partialConfigWeight bk g t ς /
                (partialPartitionFn bk g t * pinnedPartitionFn bk g t ς η))
          else 0 := fun σ => by
      split_ifs with hmatch
      · have hZp_eq : pinnedPartitionFn bk g t σ η = pinnedPartitionFn bk g t ς η := by
          unfold pinnedPartitionFn
          refine Finset.sum_congr (by
            ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h v hv => (h v hv).trans (hmatch v hv).symm,
              fun h v hv => (h v hv).trans (hmatch v hv)⟩) fun _ _ => rfl
        simp only [partialGibbsProb, pinnedGibbsProb, hZ.ne', hZp_eq, hZp_ς.ne', ↓reduceIte]
        split_ifs
        ring
      · by_cases hZp0 : pinnedPartitionFn bk g t σ η = 0
        · have hσ0 : partialConfigWeight bk g t σ = 0 := by
            by_contra hne
            have hpos := pinnedPartitionFn_pos_of_pos hk
              (lt_of_le_of_ne (hk.partialConfigWeight_nonneg g σ) (Ne.symm hne)) η
            exact hpos.ne' hZp0
          simp [partialGibbsProb, hZ.ne', hσ0]
        · simp [pinnedGibbsProb, hZp0, hmatch]
    simp_rw [hterm]
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    have hfilt : (Finset.univ.filter fun σ : Fin n → Ω => ∀ v : Fin n, η v = true → ς v = σ v) =
        Finset.univ.filter fun σ : Fin n → Ω => ∀ v : Fin n, η v = true → σ v = ς v := by
      ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h v hv => (h v hv).symm, fun h v hv => (h v hv).symm⟩
    rw [hfilt, show ∑ σ ∈ Finset.univ.filter
        (fun σ : Fin n → Ω => ∀ v : Fin n, η v = true → σ v = ς v),
        partialConfigWeight bk g t σ = pinnedPartitionFn bk g t ς η by rfl]
    simp only [partialGibbsProb, hZ.ne', ↓reduceIte]
    field_simp [hZ.ne', hZp_ς.ne']

theorem expected_barycenter_l1_le {d n j : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hj2 : 2 * j < d * n) {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {bk : BetheKernel Ω} {t s θ₀ : ℝ}
    (hk : SafeBetheKernel bk t) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hθ₀ : 0 < θ₀)
    (ha : 0 < partialFirstMoment d n j bk t)
    (hhi : (2 * (j : ℝ)) / ((d * n : ℕ) : ℝ) ≤ 1 - θ₀) :
    ∫ x, (if hS : (unmatchedHalfEdges x.1.1).Nonempty then
        ∑ a : Ω, |(∫ μ : Simplex Ω, μ.1 a
          ∂(empSimplexMeasure (unmatchedHalfEdges x.1.1) hS
              (fun e => pinnedSiteMarginal hk x.1.1 x.1.2 x.2 e.1) : Measure (Simplex Ω))) -
          (bk.π (t : ℂ) a).re| else 0)
      ∂((plantedPartialMeasure d n j bk t).prod (revealMeasure n s)) ≤
      (1 / θ₀) * ∫ y, profileL1Dist (profileOf y.1 y.2) (profileCenter d n j bk t)
        ∂plantedPartialMeasure d n j bk t := by
  have : Nonempty Ω := hk.nonempty
  have hcm_prob : IsProbabilityMeasure (cmPartialMeasure d n j) :=
    isProbabilityMeasure_cmPartialMeasure (by omega)
  have hq_prob : IsProbabilityMeasure (plantedPartialMeasure d n j bk t) :=
    isProbabilityMeasure_plantedPartialMeasure hk.π_nonneg hk.M_nonneg ha
  have hber_prob : IsProbabilityMeasure (bernoulliBoolMeasure s) :=
    isProbabilityMeasure_bernoulliBoolMeasure hs0 hs1
  have hdn_pos : (0 : ℝ) < ((d * n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hd hn)
  have hUn_ge : θ₀ ≤ ((d * n - 2 * j : ℕ) : ℝ) / (n : ℝ) := by
    have h1 : 2 * (j : ℝ) ≤ (1 - θ₀) * ((d * n : ℕ) : ℝ) := (div_le_iff₀ hdn_pos).mp hhi
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [le_div_iff₀ hn_pos, Nat.cast_sub (by omega : 2 * j ≤ d * n)]
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hθn : 0 ≤ θ₀ * (n : ℝ) := by positivity
    have hdn_ge : θ₀ * (n : ℝ) ≤ θ₀ * ((d : ℝ) * (n : ℝ)) := by nlinarith only [hd1, hθn]
    push_cast at h1 ⊢
    linarith only [h1, hdn_ge]
  let wG (g : RegPairing d n) : ℝ :=
    (cmPartialMeasure d n j).real {g} * partialPartitionFn bk g t / partialFirstMoment d n j bk t
  have hwG_nn : ∀ g, 0 ≤ wG g := fun g =>
    div_nonneg (mul_nonneg measureReal_nonneg (hk.partialPartitionFn_pos g).le) ha.le
  have hpt : ∀ (g : RegPairing d n) (hg : IsPartialPairingJ g j) (σ : Fin n → Ω) (ξ : Fin n → Bool),
      (if hS : (unmatchedHalfEdges g).Nonempty then
        ∑ a : Ω, |(∫ μ : Simplex Ω, μ.1 a
          ∂(empSimplexMeasure (unmatchedHalfEdges g) hS
              (fun e => pinnedSiteMarginal hk g σ ξ e.1) : Measure (Simplex Ω))) -
          (bk.π (t : ℂ) a).re| else 0) ≤
      (1 / θ₀) * ∑ ς : Fin n → Ω, pinnedGibbsProb bk g t σ ξ ς *
        profileL1Dist (profileOf g ς) (profileCenter d n j bk t) := fun g hg σ ξ => by
    have hcard_u : #(unmatchedHalfEdges g) = d * n - 2 * j := card_unmatchedHalfEdges hg
    have hSne : (unmatchedHalfEdges g).Nonempty := Finset.card_pos.mp (by omega)
    simp only [hSne, ↓reduceDIte]
    let U : ℕ := d * n - 2 * j
    let χ : (Fin n → Ω) → Ω → ℝ := fun ς a => ((intProfileOf g ς).uCount a : ℝ) / (U : ℝ)
    have hbary : ∀ a : Ω,
        (∫ μ : Simplex Ω, μ.1 a
          ∂(empSimplexMeasure (unmatchedHalfEdges g) hSne
              (fun e => pinnedSiteMarginal hk g σ ξ e.1) : Measure (Simplex Ω))) =
        ∑ ς : Fin n → Ω, pinnedGibbsProb bk g t σ ξ ς * χ ς a := fun a => by
      rw [empSimplexMeasure_integral (unmatchedHalfEdges g) hSne _ (continuous_simplex_coord a)]
      simp only [pinnedSiteMarginal, marginal1, Finset.sum_filter, hcard_u]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ς _ => ?_
      have hcnt : ∑ e ∈ unmatchedHalfEdges g,
          (if ς e.1 = a then pinnedGibbsProb bk g t σ ξ ς else 0) =
          pinnedGibbsProb bk g t σ ξ ς * ((intProfileOf g ς).uCount a : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        congr 1
        exact_mod_cast congrArg Finset.card (by ext x; simp [unmatchedHalfEdges])
      rw [hcnt]; dsimp only [χ, U]; ring
    have hstep1 : ∑ a : Ω, |(∫ μ : Simplex Ω, μ.1 a
          ∂(empSimplexMeasure (unmatchedHalfEdges g) hSne
              (fun e => pinnedSiteMarginal hk g σ ξ e.1) : Measure (Simplex Ω))) -
          (bk.π (t : ℂ) a).re| ≤
        ∑ ς : Fin n → Ω, pinnedGibbsProb bk g t σ ξ ς *
          ∑ a : Ω, |χ ς a - (bk.π (t : ℂ) a).re| := by
      simp_rw [hbary]
      calc ∑ a : Ω, |∑ ς : Fin n → Ω, pinnedGibbsProb bk g t σ ξ ς * χ ς a -
              (bk.π (t : ℂ) a).re|
          = ∑ a : Ω, |∑ ς : Fin n → Ω, pinnedGibbsProb bk g t σ ξ ς *
              (χ ς a - (bk.π (t : ℂ) a).re)| :=
            Finset.sum_congr rfl fun a _ => by
              conv_lhs =>
                rw [show (bk.π (t : ℂ) a).re =
                  (∑ ς : Fin n → Ω, pinnedGibbsProb bk g t σ ξ ς) * (bk.π (t : ℂ) a).re by
                    rw [pinnedGibbsProb_sum_eq_one hk g σ ξ, one_mul],
                  Finset.sum_mul, ← Finset.sum_sub_distrib]
              congr 1; exact Finset.sum_congr rfl fun ς _ => by ring
        _ ≤ ∑ a : Ω, ∑ ς : Fin n → Ω, pinnedGibbsProb bk g t σ ξ ς *
              |χ ς a - (bk.π (t : ℂ) a).re| :=
            Finset.sum_le_sum fun a _ => (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun ς _ => by
                rw [abs_mul, abs_of_nonneg (pinnedGibbsProb_nonneg hk g σ ξ ς)])
        _ = ∑ ς : Fin n → Ω, pinnedGibbsProb bk g t σ ξ ς *
              ∑ a : Ω, |χ ς a - (bk.π (t : ℂ) a).re| := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun ς _ => (Finset.mul_sum _ _ _).symm
    refine hstep1.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ς _ => ?_
    rw [← mul_assoc, mul_comm (1 / θ₀), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pinnedGibbsProb_nonneg hk g σ ξ ς)
    have hum := (unmatched_spin_marginal_l1_le (bk := bk) (t := t) hn hj2 hg ς).2.2
    have hmul := (mul_le_mul_of_nonneg_right hUn_ge
      (Finset.sum_nonneg fun a _ => abs_nonneg (χ ς a - (bk.π (t : ℂ) a).re))).trans hum
    calc ∑ a : Ω, |χ ς a - (bk.π (t : ℂ) a).re|
        = (1 / θ₀) * (θ₀ * ∑ a : Ω, |χ ς a - (bk.π (t : ℂ) a).re|) := by field_simp [hθ₀.ne']
      _ ≤ (1 / θ₀) * profileL1Dist (profileOf g ς) (profileCenter d n j bk t) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
  rw [revealMeasure, integral_prod_pi_eq_sum (plantedPartialMeasure d n j bk t)
    (fun _ : Fin n => bernoulliBoolMeasure s) _, Fintype.sum_prod_type]
  have hber : ∀ b : Bool, (bernoulliBoolMeasure s).real {b} = if b = true then s else 1 - s := by
    intro b; cases b
    · simp [bernoulliBoolMeasure_real_false hs1]
    · simp [bernoulliBoolMeasure_real_true hs0]
  simp_rw [hber]
  have hrhs : (1 / θ₀) * ∫ y, profileL1Dist (profileOf y.1 y.2) (profileCenter d n j bk t)
        ∂plantedPartialMeasure d n j bk t =
      ∑ g : RegPairing d n, wG g * ∑ η : Fin n → Bool,
        (∏ i : Fin n, if η i = true then s else 1 - s) *
          ((1 / θ₀) * ∑ ς : Fin n → Ω, partialGibbsProb bk g t ς *
            profileL1Dist (profileOf g ς) (profileCenter d n j bk t)) := by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type, Finset.mul_sum]
    have hber_sum : ∑ η : Fin n → Bool, (∏ i : Fin n, if η i = true then s else 1 - s) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => if b = true then s else 1 - s)]
      exact Finset.prod_eq_one fun _ _ => by simp
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Finset.sum_mul, hber_sum, one_mul]
    simp_rw [Finset.mul_sum]
    have hZ : 0 < partialPartitionFn bk g t := hk.partialPartitionFn_pos g
    refine Finset.sum_congr rfl fun ς _ => ?_
    rw [smul_eq_mul, plantedPartialMeasure_real_singleton hk.π_nonneg hk.M_nonneg ha]
    simp only [wG, partialGibbsProb, hZ.ne', ↓reduceIte]
    field_simp [hZ.ne', ha.ne']
  rw [hrhs]
  refine Finset.sum_le_sum fun g _ => ?_
  have hZ : 0 < partialPartitionFn bk g t := hk.partialPartitionFn_pos g
  by_cases hgJ : IsPartialPairingJ g j
  · have hL_eq : ∑ σ : Fin n → Ω, (plantedPartialMeasure d n j bk t).real {(g, σ)} *
          ∑ η : Fin n → Bool, (∏ i : Fin n, if η i = true then s else 1 - s) *
            (if hS : (unmatchedHalfEdges g).Nonempty then
              ∑ a : Ω, |(∫ μ : Simplex Ω, μ.1 a
                ∂(empSimplexMeasure (unmatchedHalfEdges g) hS
                    (fun e => pinnedSiteMarginal hk g σ η e.1) : Measure (Simplex Ω))) -
                (bk.π (t : ℂ) a).re| else 0) =
        ∑ σ : Fin n → Ω, ∑ η : Fin n → Bool,
          (plantedPartialMeasure d n j bk t).real {(g, σ)} *
            (∏ i : Fin n, if η i = true then s else 1 - s) *
            (if hS : (unmatchedHalfEdges g).Nonempty then
              ∑ a : Ω, |(∫ μ : Simplex Ω, μ.1 a
                ∂(empSimplexMeasure (unmatchedHalfEdges g) hS
                    (fun e => pinnedSiteMarginal hk g σ η e.1) : Measure (Simplex Ω))) -
                (bk.π (t : ℂ) a).re| else 0) := by
      simp_rw [Finset.mul_sum, ← mul_assoc]
    have hR_eq : wG g * ∑ η : Fin n → Bool, (∏ i : Fin n, if η i = true then s else 1 - s) *
          ((1 / θ₀) * ∑ ς : Fin n → Ω, partialGibbsProb bk g t ς *
            profileL1Dist (profileOf g ς) (profileCenter d n j bk t)) =
        ∑ η : Fin n → Bool, wG g * (∏ i : Fin n, if η i = true then s else 1 - s) *
          ((1 / θ₀) * ∑ ς : Fin n → Ω, partialGibbsProb bk g t ς *
            profileL1Dist (profileOf g ς) (profileCenter d n j bk t)) := by
      rw [Finset.mul_sum]; simp_rw [← mul_assoc]
    rw [hL_eq, hR_eq]
    have hstep_g : ∑ σ : Fin n → Ω, ∑ η : Fin n → Bool,
          (plantedPartialMeasure d n j bk t).real {(g, σ)} *
            (∏ i : Fin n, if η i = true then s else 1 - s) *
            (if hS : (unmatchedHalfEdges g).Nonempty then
              ∑ a : Ω, |(∫ μ : Simplex Ω, μ.1 a
                ∂(empSimplexMeasure (unmatchedHalfEdges g) hS
                    (fun e => pinnedSiteMarginal hk g σ η e.1) : Measure (Simplex Ω))) -
                (bk.π (t : ℂ) a).re| else 0) ≤
        ∑ η : Fin n → Bool,
          wG g * (∏ i : Fin n, if η i = true then s else 1 - s) *
            ((1 / θ₀) * ∑ σ : Fin n → Ω, partialGibbsProb bk g t σ *
              ∑ ς : Fin n → Ω, pinnedGibbsProb bk g t σ η ς *
                profileL1Dist (profileOf g ς) (profileCenter d n j bk t)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun η _ => ?_
      have hprod_nn : 0 ≤ ∏ i : Fin n, if η i = true then s else 1 - s :=
        Finset.prod_nonneg fun i _ => by split_ifs <;> linarith only [hs0, hs1]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [plantedPartialMeasure_real_singleton hk.π_nonneg hk.M_nonneg ha]
      have hcoeff : (cmPartialMeasure d n j).real {g} * partialConfigWeight bk g t σ /
            partialFirstMoment d n j bk t * (∏ i : Fin n, if η i = true then s else 1 - s) =
          wG g * ((∏ i : Fin n, if η i = true then s else 1 - s) * partialGibbsProb bk g t σ) := by
        simp only [wG, partialGibbsProb, hZ.ne', ↓reduceIte]; field_simp [hZ.ne', ha.ne']
      rw [hcoeff]
      have hw_nn : 0 ≤ wG g * ((∏ i : Fin n, if η i = true then s else 1 - s) *
          partialGibbsProb bk g t σ) :=
        mul_nonneg (hwG_nn g) (mul_nonneg hprod_nn (by
          simp only [partialGibbsProb, hZ.ne', ↓reduceIte]
          exact div_nonneg (hk.partialConfigWeight_nonneg g σ) hZ.le))
      calc _ ≤ wG g * ((∏ i : Fin n, if η i = true then s else 1 - s) *
              partialGibbsProb bk g t σ) *
              ((1 / θ₀) * ∑ ς : Fin n → Ω, pinnedGibbsProb bk g t σ η ς *
                profileL1Dist (profileOf g ς) (profileCenter d n j bk t)) :=
            mul_le_mul_of_nonneg_left (hpt g hgJ σ η) hw_nn
        _ = _ := by ring
    refine hstep_g.trans_eq ?_
    refine Finset.sum_congr rfl fun η _ => ?_
    congr 1; congr 1
    exact sum_pinnedGibbsProb_mul_eq hk g η
      (fun ς => profileL1Dist (profileOf g ς) (profileCenter d n j bk t))
  · have hcm0 : (cmPartialMeasure d n j).real {g} = 0 := by
      rw [cmPartialMeasure, Measure.real, Finset.uniformOn_coe_finset_apply_singleton]
      simp [hgJ]
    have hw0 : wG g = 0 := by simp [wG, hcm0]
    have hpp0 : ∀ σ : Fin n → Ω, (plantedPartialMeasure d n j bk t).real {(g, σ)} = 0 := fun σ => by
      rw [plantedPartialMeasure_real_singleton hk.π_nonneg hk.M_nonneg ha, hcm0]; simp
    simp [hw0, hpp0]

end FinitePinningAndBarycenter

/-! ### 3. Step 3: Cavity Increment Upper Bound and Telescoping `f_n / n` -/

section CavityIncrementFunctional

/-- Limiting cavity free-energy increment functional `Φ_{bk, d, t, s, θ}(ν)` evaluated on a
probability measure `ν` on `Simplex Ω`. -/
@[expose] noncomputable def cavityIncrementFunctional {Ω : Type*} [Fintype Ω]
    (bk : BetheKernel Ω) (d : ℕ) (t s θ : ℝ) (ν : ProbabilityMeasure (Simplex Ω)) : ℝ :=
  (∑ l ∈ Finset.range (d + 1), binomPMF d θ l *
    ((1 - s) * (∫ μ : Fin l → Simplex Ω,
        cavityVertexFactor bk l t μ * Real.log (cavityVertexFactor bk l t μ)
        ∂Measure.pi (fun _ : Fin l => (ν : Measure (Simplex Ω)))) +
      s * ∑ a : Ω, (bk.π (t : ℂ) a).re *
        ∫ μ : Fin l → Simplex Ω,
          (∏ i : Fin l, ∑ b : Ω, (bk.M (t : ℂ) a b).re * (μ i).1 b) *
            Real.log (∏ i : Fin l, ∑ b : Ω, (bk.M (t : ℂ) a b).re * (μ i).1 b)
          ∂Measure.pi (fun _ : Fin l => (ν : Measure (Simplex Ω))))) -
    (θ * (d : ℝ) / 2) * (∫ p : Simplex Ω × Simplex Ω,
      cavityEdgeFactor bk t p.1 p.2 * Real.log (cavityEdgeFactor bk t p.1 p.2)
      ∂((ν : Measure (Simplex Ω)).prod (ν : Measure (Simplex Ω))))

theorem continuous_cavityIncrementFunctional {Ω : Type*} [Fintype Ω]
    (bk : BetheKernel Ω) (d : ℕ) (t s θ : ℝ) :
    Continuous (cavityIncrementFunctional bk d t s θ) := by
  unfold cavityIncrementFunctional
  refine (continuous_finsetSum _ fun l _ => continuous_const.mul ?_).sub
    (continuous_const.mul (continuous_integral_prod_of_continuous
      (Real.continuous_mul_log.comp (continuous_finsetSum _ fun a _ =>
        continuous_finsetSum _ fun b _ =>
          (((continuous_simplex_coord a).comp continuous_fst).mul continuous_const).mul
            ((continuous_simplex_coord b).comp continuous_snd)))))
  have hV_cont : Continuous (fun μ : Fin l → Simplex Ω =>
      cavityVertexFactor bk l t μ * Real.log (cavityVertexFactor bk l t μ)) :=
    Real.continuous_mul_log.comp (continuous_finsetSum _ fun a _ =>
      continuous_const.mul (continuous_finsetProd _ fun i _ =>
        continuous_finsetSum _ fun b _ =>
          continuous_const.mul ((continuous_simplex_coord b).comp (continuous_apply i))))
  have hT_cont : ∀ a : Ω, Continuous (fun μ : Fin l → Simplex Ω =>
      (∏ i : Fin l, ∑ b : Ω, (bk.M (t : ℂ) a b).re * (μ i).1 b) *
        Real.log (∏ i : Fin l, ∑ b : Ω, (bk.M (t : ℂ) a b).re * (μ i).1 b)) := fun a =>
    Real.continuous_mul_log.comp (continuous_finsetProd _ fun i _ =>
      continuous_finsetSum _ fun b _ =>
        continuous_const.mul ((continuous_simplex_coord b).comp (continuous_apply i)))
  exact (continuous_const.mul (continuous_integral_pi_of_continuous hV_cont)).add
    (continuous_const.mul (continuous_finsetSum _ fun a _ =>
      continuous_const.mul (continuous_integral_pi_of_continuous (hT_cont a))))

theorem abs_cavityIncrementFunctional_le {Ω : Type*} [Fintype Ω]
    {bk : BetheKernel Ω} {d : ℕ} {t s θ : ℝ}
    (hk : SafeBetheKernel bk t) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (ν : ProbabilityMeasure (Simplex Ω)) :
    |cavityIncrementFunctional bk d t s θ ν| ≤
      (1 + kernelMax bk t ^ (2 * d)) + (d : ℝ) * (1 + kernelMax bk t ^ 2) := by
  let Mmax : ℝ := kernelMax bk t
  have hMmax1 : 1 ≤ Mmax := one_le_kernelMax hk
  have hE_bd : |∫ p : Simplex Ω × Simplex Ω,
      cavityEdgeFactor bk t p.1 p.2 * Real.log (cavityEdgeFactor bk t p.1 p.2)
      ∂((ν : Measure (Simplex Ω)).prod (ν : Measure (Simplex Ω)))| ≤ 1 + Mmax ^ 2 := by
    let P2 := (ν : Measure (Simplex Ω)).prod (ν : Measure (Simplex Ω))
    calc |∫ p, _ ∂P2| ≤ ∫ p, |_| ∂P2 := abs_integral_le_integral_abs
      _ ≤ ∫ _p, (1 + Mmax ^ 2) ∂P2 :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const _)
            (ae_of_all _ fun p => by
              have hnn : 0 ≤ cavityEdgeFactor bk t p.1 p.2 :=
                Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
                  mul_nonneg (mul_nonneg (p.1.2.1 a) (hk.M_nonneg a b)) (p.2.2.1 b)
              have hle : cavityEdgeFactor bk t p.1 p.2 ≤ Mmax := by
                calc ∑ a : Ω, ∑ b : Ω, p.1.1 a * (bk.M (t : ℂ) a b).re * p.2.1 b
                    ≤ ∑ a : Ω, ∑ b : Ω, p.1.1 a * Mmax * p.2.1 b :=
                      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
                        mul_le_mul_of_nonneg_right
                          (mul_le_mul_of_nonneg_left (M_re_le_kernelMax hk a b) (p.1.2.1 a))
                          (p.2.2.1 b)
                  _ = Mmax := by
                      simp_rw [← Finset.mul_sum, p.2.2.2, mul_one, ← Finset.sum_mul,
                        p.1.2.2, one_mul]
              exact abs_mul_log_le hnn hle)
      _ = 1 + Mmax ^ 2 := by rw [integral_const, probReal_univ, one_smul]
  have hV_bd : ∀ l ≤ d, |(1 - s) * (∫ μ : Fin l → Simplex Ω,
        cavityVertexFactor bk l t μ * Real.log (cavityVertexFactor bk l t μ)
        ∂Measure.pi (fun _ : Fin l => (ν : Measure (Simplex Ω)))) +
      s * ∑ a : Ω, (bk.π (t : ℂ) a).re *
        ∫ μ : Fin l → Simplex Ω,
          (∏ i : Fin l, ∑ b : Ω, (bk.M (t : ℂ) a b).re * (μ i).1 b) *
            Real.log (∏ i : Fin l, ∑ b : Ω, (bk.M (t : ℂ) a b).re * (μ i).1 b)
          ∂Measure.pi (fun _ : Fin l => (ν : Measure (Simplex Ω)))| ≤ 1 + Mmax ^ (2 * d) := by
    intro l hld
    let Pl := Measure.pi (fun _ : Fin l => (ν : Measure (Simplex Ω)))
    have hT_pt : ∀ a : Ω, ∀ μ : Fin l → Simplex Ω,
        0 ≤ (∏ i : Fin l, ∑ b : Ω, (bk.M (t : ℂ) a b).re * (μ i).1 b) ∧
        (∏ i : Fin l, ∑ b : Ω, (bk.M (t : ℂ) a b).re * (μ i).1 b) ≤ Mmax ^ d := fun a μ =>
      ⟨Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun b _ =>
          mul_nonneg (hk.M_nonneg a b) ((μ i).2.1 b),
        (calc ∏ i : Fin l, ∑ b : Ω, (bk.M (t : ℂ) a b).re * (μ i).1 b
            ≤ ∏ _i : Fin l, Mmax := Finset.prod_le_prod₀
                (fun i _ => Finset.sum_nonneg fun b _ => mul_nonneg (hk.M_nonneg a b) ((μ i).2.1 b))
                (fun i _ => calc ∑ b : Ω, (bk.M (t : ℂ) a b).re * (μ i).1 b
                    ≤ ∑ b : Ω, Mmax * (μ i).1 b := Finset.sum_le_sum fun b _ =>
                      mul_le_mul_of_nonneg_right (M_re_le_kernelMax hk a b) ((μ i).2.1 b)
                  _ = Mmax := by rw [← Finset.mul_sum, (μ i).2.2, mul_one])
          _ = Mmax ^ l := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]).trans
          (pow_le_pow_right₀ hMmax1 hld)⟩
    have hI1 : |∫ μ : Fin l → Simplex Ω,
        cavityVertexFactor bk l t μ * Real.log (cavityVertexFactor bk l t μ) ∂Pl| ≤
        1 + Mmax ^ (2 * d) := by
      calc |∫ μ, _ ∂Pl| ≤ ∫ μ, |_| ∂Pl := abs_integral_le_integral_abs
        _ ≤ ∫ _μ, (1 + Mmax ^ (2 * d)) ∂Pl :=
            integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const _)
              (ae_of_all _ fun μ => by
                have hnn : 0 ≤ cavityVertexFactor bk l t μ := Finset.sum_nonneg fun a _ =>
                  mul_nonneg (hk.π_nonneg a) (hT_pt a μ).1
                have hle : cavityVertexFactor bk l t μ ≤ Mmax ^ d := by
                  calc ∑ a : Ω, (bk.π (t : ℂ) a).re * _
                      ≤ ∑ a : Ω, (bk.π (t : ℂ) a).re * Mmax ^ d := Finset.sum_le_sum fun a _ =>
                        mul_le_mul_of_nonneg_left (hT_pt a μ).2 (hk.π_nonneg a)
                    _ = Mmax ^ d := by rw [← Finset.sum_mul, hk.π_sum, one_mul]
                exact (abs_mul_log_le hnn hle).trans_eq (by rw [← pow_mul, mul_comm]))
        _ = 1 + Mmax ^ (2 * d) := by rw [integral_const, probReal_univ, one_smul]
    have hI2 : |∑ a : Ω, (bk.π (t : ℂ) a).re * ∫ μ : Fin l → Simplex Ω,
        (∏ i : Fin l, ∑ b : Ω, (bk.M (t : ℂ) a b).re * (μ i).1 b) *
          Real.log (∏ i : Fin l, ∑ b : Ω, (bk.M (t : ℂ) a b).re * (μ i).1 b) ∂Pl| ≤
        1 + Mmax ^ (2 * d) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ a : Ω, (bk.π (t : ℂ) a).re * (1 + Mmax ^ (2 * d)) := by
            refine Finset.sum_le_sum fun a _ => ?_
            rw [abs_mul, abs_of_nonneg (hk.π_nonneg a)]
            refine mul_le_mul_of_nonneg_left ?_ (hk.π_nonneg a)
            calc |∫ μ, _ ∂Pl| ≤ ∫ μ, |_| ∂Pl := abs_integral_le_integral_abs
              _ ≤ ∫ _μ, (1 + Mmax ^ (2 * d)) ∂Pl :=
                  integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const _)
                    (ae_of_all _ fun μ => (abs_mul_log_le (hT_pt a μ).1 (hT_pt a μ).2).trans_eq
                      (by rw [← pow_mul, mul_comm]))
              _ = 1 + Mmax ^ (2 * d) := by rw [integral_const, probReal_univ, one_smul]
        _ = 1 + Mmax ^ (2 * d) := by rw [← Finset.sum_mul, hk.π_sum, one_mul]
    calc |(1 - s) * _ + s * _| ≤ |(1 - s) * _| + |s * _| := abs_add_le _ _
      _ = (1 - s) * |_| + s * |_| := by
          rw [abs_mul (1 - s), abs_mul s, abs_of_nonneg (sub_nonneg.mpr hs1), abs_of_nonneg hs0]
      _ ≤ (1 - s) * (1 + Mmax ^ (2 * d)) + s * (1 + Mmax ^ (2 * d)) :=
          add_le_add (mul_le_mul_of_nonneg_left hI1 (sub_nonneg.mpr hs1))
            (mul_le_mul_of_nonneg_left hI2 hs0)
      _ = 1 + Mmax ^ (2 * d) := by ring
  unfold cavityIncrementFunctional
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ l ∈ Finset.range (d + 1), binomPMF d θ l * (1 + Mmax ^ (2 * d)) := by
          refine Finset.sum_le_sum fun l hl => ?_
          have hpmf_nn : 0 ≤ binomPMF d θ l := by
            unfold binomPMF
            exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hθ0 _))
              (pow_nonneg (sub_nonneg.mpr hθ1) _)
          rw [abs_mul, abs_of_nonneg hpmf_nn]
          exact mul_le_mul_of_nonneg_left
            (hV_bd l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))) hpmf_nn
      _ = 1 + Mmax ^ (2 * d) := by rw [← Finset.sum_mul, sum_binomPMF_eq_one, one_mul]
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ θ * (d : ℝ) / 2)]
    calc (θ * (d : ℝ) / 2) * |_| ≤ (d : ℝ) * (1 + Mmax ^ 2) :=
          mul_le_mul (by nlinarith only [hθ1, Nat.cast_nonneg (α := ℝ) d]) hE_bd (abs_nonneg _)
            (Nat.cast_nonneg d)

theorem cavityIncrementFunctional_le_on_cavityDist {Ω : Type*} [Fintype Ω]
    {bk : BetheKernel Ω} {d : ℕ} {t s θ : ℝ}
    (hk : SafeBetheKernel bk t) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {ν : ProbabilityMeasure (Simplex Ω)}
    (hν : ν ∈ CavityMessageDist (fun a => (bk.π (t : ℂ) a).re)) :
    let Mmax := kernelMax bk t
    let M_B := (1 + Mmax ^ (2 * d)) + (d : ℝ) * (1 + Mmax ^ 2) + (d : ℝ) * (1 + Mmax) ^ 2
    cavityIncrementFunctional bk d t s θ ν ≤ maxRevealedBethe bk d t s + (1 - θ ^ d) * M_B := by
  intro Mmax M_B
  have hMmax1 : 1 ≤ Mmax := one_le_kernelMax hk
  have hpmf_nn : ∀ l : ℕ, 0 ≤ binomPMF d θ l := fun l => by
    unfold binomPMF
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hθ0 _))
      (pow_nonneg (sub_nonneg.mpr hθ1) _)
  have hstep1 : cavityIncrementFunctional bk d t s θ ν ≤
      ∑ l ∈ Finset.range (d + 1), binomPMF d θ l * revealedBetheFunctional bk l t s ν := by
    have hV_sum : ∑ l ∈ Finset.range (d + 1), binomPMF d θ l *
          ((1 - s) * (∫ μ : Fin l → Simplex Ω,
              cavityVertexFactor bk l t μ * Real.log (cavityVertexFactor bk l t μ)
              ∂Measure.pi (fun _ : Fin l => (ν : Measure (Simplex Ω)))) +
            s * ∑ a : Ω, (bk.π (t : ℂ) a).re *
              ∫ μ : Fin l → Simplex Ω,
                (∏ i : Fin l, ∑ b : Ω, (bk.M (t : ℂ) a b).re * (μ i).1 b) *
                  Real.log (∏ i : Fin l, ∑ b : Ω, (bk.M (t : ℂ) a b).re * (μ i).1 b)
                ∂Measure.pi (fun _ : Fin l => (ν : Measure (Simplex Ω)))) ≤
        ∑ l ∈ Finset.range (d + 1), binomPMF d θ l *
          ((∫ μ : Fin l → Simplex Ω,
              cavityVertexFactor bk l t μ * Real.log (cavityVertexFactor bk l t μ)
              ∂Measure.pi (fun _ : Fin l => (ν : Measure (Simplex Ω)))) +
            (l : ℝ) * s * bethePinningTerm bk t ν) :=
      Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
        (vertex_pinning_entropy_bound hk hs0 l hν) (hpmf_nn l)
    have hE_eq : (θ * (d : ℝ) / 2) * (∫ p : Simplex Ω × Simplex Ω,
          cavityEdgeFactor bk t p.1 p.2 * Real.log (cavityEdgeFactor bk t p.1 p.2)
          ∂((ν : Measure (Simplex Ω)).prod (ν : Measure (Simplex Ω)))) =
        ∑ l ∈ Finset.range (d + 1), binomPMF d θ l *
          (((l : ℝ) / 2) * (∫ p : Simplex Ω × Simplex Ω,
            cavityEdgeFactor bk t p.1 p.2 * Real.log (cavityEdgeFactor bk t p.1 p.2)
            ∂((ν : Measure (Simplex Ω)).prod (ν : Measure (Simplex Ω))))) := by
      have hmean : ∑ l ∈ Finset.range (d + 1), binomPMF d θ l * ((l : ℝ) / 2) =
          θ * (d : ℝ) / 2 := by
        calc ∑ l ∈ Finset.range (d + 1), binomPMF d θ l * ((l : ℝ) / 2)
            = (∑ l ∈ Finset.range (d + 1), (l : ℝ) * binomPMF d θ l) / 2 := by
              rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = θ * (d : ℝ) / 2 := by rw [sum_mul_binomPMF]; ring
      rw [← hmean, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    unfold cavityIncrementFunctional
    rw [hE_eq]
    refine (sub_le_sub_right hV_sum _).trans_eq ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by
      unfold revealedBetheFunctional betheFunctionalInt; ring
  have hrev_le : ∀ l ≤ d, revealedBetheFunctional bk l t s ν ≤ M_B := fun l hld => by
    have hbethe_bd : |betheFunctionalInt bk l t ν| ≤
        (1 + Mmax ^ (2 * d)) + (d : ℝ) * (1 + Mmax ^ 2) := by
      have h0 := abs_cavityIncrementFunctional_le (d := l) hk le_rfl zero_le_one zero_le_one le_rfl
        ν
      have heq : cavityIncrementFunctional bk l t 0 1 ν = betheFunctionalInt bk l t ν := by
        unfold cavityIncrementFunctional betheFunctionalInt
        have hbin : ∀ r ∈ Finset.range (l + 1), binomPMF l 1 r = if r = l then 1 else 0 :=
          fun r hr => by
            have hrl : r ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            unfold binomPMF; split_ifs with h
            · subst h; simp
            · have hpos : 0 < l - r := by omega
              simp [zero_pow (Nat.ne_of_gt hpos)]
        have hsum : ∑ r ∈ Finset.range (l + 1), binomPMF l 1 r *
              ((1 - 0) * (∫ μ : Fin r → Simplex Ω,
                cavityVertexFactor bk r t μ * Real.log (cavityVertexFactor bk r t μ)
                ∂Measure.pi (fun _ : Fin r => (ν : Measure (Simplex Ω)))) +
              0 * ∑ a : Ω, (bk.π (t : ℂ) a).re *
                ∫ μ : Fin r → Simplex Ω,
                  (∏ i : Fin r, ∑ b : Ω, (bk.M (t : ℂ) a b).re * (μ i).1 b) *
                    Real.log (∏ i : Fin r, ∑ b : Ω, (bk.M (t : ℂ) a b).re * (μ i).1 b)
                  ∂Measure.pi (fun _ : Fin r => (ν : Measure (Simplex Ω)))) =
            ∫ μ : Fin l → Simplex Ω,
              cavityVertexFactor bk l t μ * Real.log (cavityVertexFactor bk l t μ)
              ∂Measure.pi (fun _ : Fin l => (ν : Measure (Simplex Ω))) := by
          rw [Finset.sum_congr rfl fun r hr => by rw [hbin r hr]]
          simp
        rw [hsum]; ring
      rw [← heq]
      refine h0.trans (add_le_add (add_le_add le_rfl (pow_le_pow_right₀ hMmax1 (by omega)))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hld) (by positivity)))
    have hpin_bd : bethePinningTerm bk t ν ≤ (1 + Mmax) ^ 2 := by
      unfold bethePinningTerm
      calc ∫ μ : Simplex Ω, _ ∂(ν : Measure (Simplex Ω))
          ≤ ∫ _μ : Simplex Ω, (1 + Mmax) ^ 2 ∂(ν : Measure (Simplex Ω)) :=
            integral_mono_of_nonneg (ae_of_all _ fun _ => Finset.sum_nonneg fun a _ =>
              mul_nonneg (hk.π_nonneg a) (sq_nonneg _)) (integrable_const _)
              (ae_of_all _ fun μ => by
                calc ∑ a : Ω, (bk.π (t : ℂ) a).re *
                        ((∑ b : Ω, (bk.M (t : ℂ) a b).re * μ.1 b) - 1) ^ 2
                    ≤ ∑ a : Ω, (bk.π (t : ℂ) a).re * (1 + Mmax) ^ 2 :=
                      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (by
                        have hnn : 0 ≤ ∑ b : Ω, (bk.M (t : ℂ) a b).re * μ.1 b :=
                          Finset.sum_nonneg fun b _ => mul_nonneg (hk.M_nonneg a b) (μ.2.1 b)
                        have hle : ∑ b : Ω, (bk.M (t : ℂ) a b).re * μ.1 b ≤ Mmax := by
                          calc _ ≤ ∑ b : Ω, Mmax * μ.1 b := Finset.sum_le_sum fun b _ =>
                                mul_le_mul_of_nonneg_right (M_re_le_kernelMax hk a b) (μ.2.1 b)
                            _ = Mmax := by rw [← Finset.mul_sum, μ.2.2, mul_one]
                        nlinarith only [hnn, hle, hMmax1]) (hk.π_nonneg a)
                  _ = (1 + Mmax) ^ 2 := by rw [← Finset.sum_mul, hk.π_sum, one_mul])
        _ = (1 + Mmax) ^ 2 := by rw [integral_const, probReal_univ, one_smul]
    have hpin_nn : 0 ≤ bethePinningTerm bk t ν :=
      integral_nonneg fun μ => Finset.sum_nonneg fun a _ =>
        mul_nonneg (hk.π_nonneg a) (sq_nonneg _)
    have hls : (l : ℝ) * s ≤ (d : ℝ) := by
      have hl_le : (l : ℝ) ≤ (d : ℝ) := by exact_mod_cast hld
      nlinarith only [hl_le, hs0, hs1]
    unfold revealedBetheFunctional
    have h1 := (abs_le.mp hbethe_bd).2
    have h2 : (l : ℝ) * s * bethePinningTerm bk t ν ≤ (d : ℝ) * (1 + Mmax) ^ 2 :=
      mul_le_mul hls hpin_bd hpin_nn (Nat.cast_nonneg d)
    dsimp only [M_B]; linarith only [h1, h2]
  have hmax_ge : revealedBetheFunctional bk d t s ν ≤ maxRevealedBethe bk d t s := by
    have hbdd : BddAbove (revealedBetheFunctional bk d t s ''
        CavityMessageDist (fun a => (bk.π (t : ℂ) a).re)) :=
      ((isCompact_cavityMessageDist _).image (continuous_revealedBetheFunctional bk d t s)).bddAbove
    exact le_csSup hbdd ⟨ν, hν, rfl⟩
  have hmax_nn : 0 ≤ maxRevealedBethe bk d t s := maxRevealedBethe_nonneg hk d s
  have hbind : binomPMF d θ d = θ ^ d := by unfold binomPMF; simp
  have hsum_lt : ∑ l ∈ Finset.range d, binomPMF d θ l = 1 - θ ^ d := by
    have h1 := sum_binomPMF_eq_one d θ
    rw [Finset.sum_range_succ, hbind] at h1; linarith only [h1]
  refine hstep1.trans ?_
  rw [Finset.sum_range_succ, hbind]
  have h1 : ∑ l ∈ Finset.range d, binomPMF d θ l * revealedBetheFunctional bk l t s ν ≤
      (1 - θ ^ d) * M_B := by
    calc _ ≤ ∑ l ∈ Finset.range d, binomPMF d θ l * M_B :=
          Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left
            (hrev_le l (Nat.le_of_lt (Finset.mem_range.mp hl))) (hpmf_nn l)
      _ = (1 - θ ^ d) * M_B := by rw [← Finset.sum_mul, hsum_lt]
  have h2 : θ ^ d * revealedBetheFunctional bk d t s ν ≤ maxRevealedBethe bk d t s := by
    calc θ ^ d * revealedBetheFunctional bk d t s ν
        ≤ θ ^ d * maxRevealedBethe bk d t s :=
          mul_le_mul_of_nonneg_left hmax_ge (pow_nonneg hθ0 d)
      _ ≤ 1 * maxRevealedBethe bk d t s :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ hθ0 hθ1) hmax_nn
      _ = maxRevealedBethe bk d t s := one_mul _
  linarith only [h1, h2]

end CavityIncrementFunctional

end Papers.arxiv_2610_40510
