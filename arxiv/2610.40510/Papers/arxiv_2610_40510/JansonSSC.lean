module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2610_40510.HolomorphicRSSC

import Mathlib.Probability.Independence.InfinitePi
import PaperLib.Probability.Combinatorics.BollobasWormaldShortCyclesCore2

/-!
# Janson's Small Subgraph Conditioning (Real-Line Theorem 3.6)

This module formalizes Section 3 (Theorem 3.6) of:
Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
*Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold*,
arXiv:2610.40510v2 (2026).

## Main declarations

* `Papers.arxiv_2610_40510.poissonProductMeasure`: the canonical product Poisson measure on
  `ℕ → ℕ` with coordinate rates `lam (k + 1)`.
* `Papers.arxiv_2610_40510.poissonPointProb`, `Papers.arxiv_2610_40510.cycleWeight`, and
  `Papers.arxiv_2610_40510.realCycleProductPartial`: finite-prefix Poisson weights and real-line
  cycle partial products.
* `Papers.arxiv_2610_40510.real_cycle_product_well_defined_and_pos`: real-line convergence,
  nonnegativity, and conditional positivity on `{Z 1 = 0 ∧ Z 2 = 0}`.
* `Papers.arxiv_2610_40510.janson_small_subgraph_conditioning` (Theorem 3.6): real-line small
  subgraph conditioning giving joint convergence in distribution `(F_n, X_{1,n}, …, X_{m,n}) ⇒
  (W, Z_1, …, Z_m)` against all bounded continuous test functions, together with the lower-tail
  corollary `Papers.arxiv_2610_40510.janson_ssc_lower_tail_given_simple`.
-/

public section

open Complex Filter MeasureTheory Metric ProbabilityTheory Set TopologicalSpace Topology
open PaperLib.Probability.Combinatorics.BollobasWormaldShortCycles
open TauCeti.HolomorphicFunctions (extend)
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2610_40510

/-! ### Section 1: Canonical Independent Poisson Space and Finite-Prefix Weights -/

/-- The canonical infinite product measure on `ℕ → ℕ` whose `k`-th coordinate has law
`Poisson(lam (k + 1))`. -/
@[expose] noncomputable def poissonProductMeasure (lam : ℕ → ℝ) : Measure (ℕ → ℕ) :=
  Measure.infinitePi fun k : ℕ => poissonMeasure (Real.toNNReal (lam (k + 1)))

instance isProbabilityMeasure_poissonProductMeasure (lam : ℕ → ℝ) :
    IsProbabilityMeasure (poissonProductMeasure lam) := by
  unfold poissonProductMeasure; infer_instance

/-- Joint point mass `∏_{i < m} exp(-λ_{i+1}) λ_{i+1}^{c_i} / c_i!` for independent
`Poisson(λ_{i+1})` counts. -/
@[expose] noncomputable def poissonPointProb (lam : ℕ → ℝ) (m : ℕ) (c : Fin m → ℕ) : ℝ :=
  ∏ i : Fin m, Real.exp (-lam (i.1 + 1)) * lam (i.1 + 1) ^ c i / ((c i).factorial : ℝ)

/-- Deterministic `m`-prefix cycle weight `∏_{i < m} (1 + δ_{i+1})^{c_i} exp(-λ_{i+1} δ_{i+1})`. -/
@[expose] noncomputable def cycleWeight (lam δ : ℕ → ℝ) (m : ℕ) (c : Fin m → ℕ) : ℝ :=
  ∏ i : Fin m, (1 + δ (i.1 + 1)) ^ c i * Real.exp (-lam (i.1 + 1) * δ (i.1 + 1))

/-- Real-line `N`-th partial cycle product
`W_N(ω) = ∏_{k=0}^{N-1} (1 + δ_{k+1})^{Z_{k+1}(ω)} exp(-λ_{k+1} δ_{k+1})`. -/
@[expose] noncomputable def realCycleProductPartial {Ω : Type*} (lam δ : ℕ → ℝ)
    (Z : ℕ → Ω → ℕ) (N : ℕ) (ω : Ω) : ℝ :=
  ∏ k ∈ Finset.range N,
    (1 + δ (k + 1)) ^ (Z (k + 1) ω) * Real.exp (-lam (k + 1) * δ (k + 1))

theorem realCycleProductPartial_eq_cycleWeight {Ω : Type*} (lam δ : ℕ → ℝ)
    (Z : ℕ → Ω → ℕ) (m : ℕ) (ω : Ω) :
    realCycleProductPartial lam δ Z m ω = cycleWeight lam δ m (fun i : Fin m => Z (i.1 + 1) ω) :=
  (Fin.prod_univ_eq_prod_range (fun k =>
    (1 + δ (k + 1)) ^ (Z (k + 1) ω) * Real.exp (-lam (k + 1) * δ (k + 1))) m).symm

theorem poissonPointProb_nonneg {lam : ℕ → ℝ} (hlam : ∀ ℓ ≥ 1, 0 ≤ lam ℓ)
    (m : ℕ) (c : Fin m → ℕ) : 0 ≤ poissonPointProb lam m c :=
  Finset.prod_nonneg fun i _ => by
    have ha := hlam (i.1 + 1) (Nat.succ_le_succ (Nat.zero_le _))
    positivity

theorem poissonPointProb_pos {lam : ℕ → ℝ} (hlam : ∀ ℓ ≥ 1, 0 < lam ℓ)
    (m : ℕ) (c : Fin m → ℕ) : 0 < poissonPointProb lam m c :=
  Finset.prod_pos fun i _ => by
    have ha := hlam (i.1 + 1) (Nat.succ_le_succ (Nat.zero_le _))
    positivity

theorem iIndepFun_poissonProductMeasure (lam : ℕ → ℝ) :
    iIndepFun (fun (k : ℕ) (z : ℕ → ℕ) => z k) (poissonProductMeasure lam) :=
  iIndepFun_infinitePi (X := fun _ (n : ℕ) => n) fun _ => measurable_id

theorem hasLaw_eval_poissonProductMeasure (lam : ℕ → ℝ) (k : ℕ) :
    HasLaw (fun z : ℕ → ℕ => z k) (poissonMeasure (Real.toNNReal (lam (k + 1))))
      (poissonProductMeasure lam) :=
  ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval _ k⟩

/-- Any family of independent `Poisson(lam (k + 1))` random variables has prefix law equal to
the finite product of Poisson measures. -/
theorem map_prefix_eq_pi_poissonMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam : ℕ → ℝ} {Z : ℕ → Ω → ℕ}
    (hZ_meas : ∀ ℓ ≥ 1, Measurable (Z ℓ))
    (hZ_indep : iIndepFun (fun k => Z (k + 1)) P)
    (hZ_law : ∀ ℓ ≥ 1, HasLaw (Z ℓ) (poissonMeasure (Real.toNNReal (lam ℓ))) P) (m : ℕ) :
    P.map (fun ω (i : Fin m) => Z (i.1 + 1) ω) =
      Measure.pi fun i : Fin m => poissonMeasure (Real.toNNReal (lam (i.1 + 1))) := by
  have hpi : P.map (fun ω (i : Fin m) => Z (i.1 + 1) ω) =
      Measure.pi fun i : Fin m => P.map (Z (i.1 + 1)) := by
    have hind : iIndepFun (fun i : Fin m => Z (i.1 + 1)) P :=
      hZ_indep.precomp Fin.val_injective
    exact (iIndepFun_iff_map_fun_eq_pi_map fun (i : Fin m) =>
      (hZ_meas (i.1 + 1) (Nat.succ_le_succ (Nat.zero_le _))).aemeasurable).mp hind
  rw [hpi]
  congr 1; funext i
  exact (hZ_law (i.1 + 1) (Nat.succ_le_succ (Nat.zero_le _))).map_eq

theorem measureReal_prefix_eq_poissonPointProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam : ℕ → ℝ} (hlam : ∀ ℓ ≥ 1, 0 ≤ lam ℓ) {Z : ℕ → Ω → ℕ}
    (hZ_meas : ∀ ℓ ≥ 1, Measurable (Z ℓ))
    (hZ_indep : iIndepFun (fun k => Z (k + 1)) P)
    (hZ_law : ∀ ℓ ≥ 1, HasLaw (Z ℓ) (poissonMeasure (Real.toNNReal (lam ℓ))) P)
    (m : ℕ) (c : Fin m → ℕ) :
    P.real {ω | ∀ i : Fin m, Z (i.1 + 1) ω = c i} = poissonPointProb lam m c := by
  have hmeas_pre : Measurable (fun ω (i : Fin m) => Z (i.1 + 1) ω) :=
    Measurable.of_eval fun (i : Fin m) => hZ_meas (i.1 + 1) (Nat.succ_le_succ (Nat.zero_le _))
  have hset : {ω | ∀ i : Fin m, Z (i.1 + 1) ω = c i} =
      (fun ω (i : Fin m) => Z (i.1 + 1) ω) ⁻¹' {c} := by
    ext ω; simp [funext_iff]
  rw [hset, Measure.real, ← Measure.map_apply hmeas_pre (measurableSet_singleton c),
    map_prefix_eq_pi_poissonMeasure hZ_meas hZ_indep hZ_law m,
    ← Set.univ_pi_singleton, Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Measure.real, poissonMeasure_real_singleton,
    Real.coe_toNNReal _ (hlam (i.1 + 1) (Nat.succ_le_succ (Nat.zero_le _)))]

private theorem measureReal_prefix_notMem_finset {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {Y : ℕ → Ω → ℕ}
    (hY : ∀ ℓ ≥ 1, Measurable (Y ℓ)) (S : Finset (Fin m → ℕ)) :
    P.real {ω | (fun i : Fin m => Y (i.1 + 1) ω) ∉ S} =
      1 - ∑ c ∈ S, P.real {ω | ∀ i : Fin m, Y (i.1 + 1) ω = c i} := by
  have hYm : Measurable (fun ω (i : Fin m) => Y (i.1 + 1) ω) :=
    Measurable.of_eval fun (i : Fin m) => hY (i.1 + 1) (Nat.succ_le_succ (Nat.zero_le _))
  have hS_m : MeasurableSet {ω | (fun i : Fin m => Y (i.1 + 1) ω) ∈ S} :=
    hYm S.finite_toSet.measurableSet
  have hcompl : P.real {ω | (fun i : Fin m => Y (i.1 + 1) ω) ∉ S} =
      1 - P.real {ω | (fun i : Fin m => Y (i.1 + 1) ω) ∈ S} := by
    rw [show {ω | (fun i : Fin m => Y (i.1 + 1) ω) ∉ S} =
      {ω | (fun i : Fin m => Y (i.1 + 1) ω) ∈ S}ᶜ from rfl,
      probReal_compl_eq_one_sub hS_m]
  have hbi : {ω | (fun i : Fin m => Y (i.1 + 1) ω) ∈ S} =
      ⋃ c ∈ S, {ω | ∀ i : Fin m, Y (i.1 + 1) ω = c i} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun h => ⟨_, h, fun _ => rfl⟩, fun ⟨c, hc, h⟩ => (funext h) ▸ hc⟩
  rw [hcompl, hbi, measureReal_biUnion_finset
    (fun c₁ _ c₂ _ hne => Set.disjoint_left.mpr fun _ h1 h2 =>
      hne ((funext h1).symm.trans (funext h2)))
    (fun c _ => by
      rw [show {ω | ∀ i : Fin m, Y (i.1 + 1) ω = c i} =
        (fun ω (i : Fin m) => Y (i.1 + 1) ω) ⁻¹' {c} by ext; simp [funext_iff]]
      exact hYm (measurableSet_singleton c))]

private theorem setIntegral_prefix_mem_finset {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} {Y : ℕ → Ω → ℕ}
    (hY : ∀ ℓ ≥ 1, Measurable (Y ℓ)) (S : Finset (Fin m → ℕ))
    {h : Ω → ℝ} (hh : Integrable h P) {v : (Fin m → ℕ) → ℝ}
    (hv : ∀ c ∈ S, ∀ ω, (∀ i : Fin m, Y (i.1 + 1) ω = c i) → h ω = v c) :
    ∫ ω in {ω | (fun i : Fin m => Y (i.1 + 1) ω) ∈ S}, h ω ∂P =
      ∑ c ∈ S, v c * P.real {ω | ∀ i : Fin m, Y (i.1 + 1) ω = c i} := by
  have hYm : Measurable (fun ω (i : Fin m) => Y (i.1 + 1) ω) :=
    Measurable.of_eval fun (i : Fin m) => hY (i.1 + 1) (Nat.succ_le_succ (Nat.zero_le _))
  have hmeas_c : ∀ c : Fin m → ℕ, MeasurableSet {ω | ∀ i : Fin m, Y (i.1 + 1) ω = c i} :=
    fun c => by
      rw [show {ω | ∀ i : Fin m, Y (i.1 + 1) ω = c i} =
        (fun ω (i : Fin m) => Y (i.1 + 1) ω) ⁻¹' {c} by ext; simp [funext_iff]]
      exact hYm (measurableSet_singleton c)
  have hbi : {ω | (fun i : Fin m => Y (i.1 + 1) ω) ∈ S} =
      ⋃ c ∈ S, {ω | ∀ i : Fin m, Y (i.1 + 1) ω = c i} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun h => ⟨_, h, fun _ => rfl⟩, fun ⟨c, hc, h⟩ => (funext h) ▸ hc⟩
  rw [hbi, integral_biUnion_finset S (fun c _ => hmeas_c c)
    (fun c₁ _ c₂ _ hne => Set.disjoint_left.mpr fun _ h1 h2 =>
      hne ((funext h1).symm.trans (funext h2)))
    (fun _ _ => hh.integrableOn)]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [setIntegral_congr_fun (hmeas_c c) fun ω hω => hv c hc ω hω,
    setIntegral_const, smul_eq_mul, mul_comm]

private def natBox (m M : ℕ) : Finset (Fin m → ℕ) :=
  Fintype.piFinset fun _ : Fin m => Finset.range M

private theorem mem_natBox_iff {m M : ℕ} {c : Fin m → ℕ} :
    c ∈ natBox m M ↔ ∀ i : Fin m, c i < M := by
  simp [natBox]

private theorem tendsto_sum_natBox_poissonPointProb {lam : ℕ → ℝ}
    (hlam : ∀ ℓ ≥ 1, 0 ≤ lam ℓ) (m : ℕ) :
    Tendsto (fun M => ∑ c ∈ natBox m M, poissonPointProb lam m c) atTop (𝓝 1) := by
  have hfac : ∀ M, ∑ c ∈ natBox m M, poissonPointProb lam m c =
      ∏ i : Fin m, ∑ k ∈ Finset.range M,
        Real.exp (-lam (i.1 + 1)) * lam (i.1 + 1) ^ k / (k.factorial : ℝ) := fun M => by
    simp only [natBox, poissonPointProb]
    exact Finset.sum_prod_piFinset (Finset.range M) fun (i : Fin m) (k : ℕ) =>
      Real.exp (-lam (i.1 + 1)) * lam (i.1 + 1) ^ k / (k.factorial : ℝ)
  simp_rw [hfac]
  rw [show (1 : ℝ) = ∏ _ : Fin m, (1 : ℝ) by simp]
  refine tendsto_finsetProd Finset.univ fun i _ => ?_
  have ha := hlam (i.1 + 1) (Nat.succ_le_succ (Nat.zero_le _))
  have h1 := hasSum_one_poissonMeasure (Real.toNNReal (lam (i.1 + 1)))
  rw [Real.coe_toNNReal _ ha] at h1
  exact h1.tendsto_sum_nat

private theorem tendsto_sum_natBox_cycleWeight_sq_mul_poissonPointProb (lam δ : ℕ → ℝ) (m : ℕ) :
    Tendsto (fun M => ∑ c ∈ natBox m M, cycleWeight lam δ m c ^ 2 * poissonPointProb lam m c)
      atTop (𝓝 (Real.exp (∑ i : Fin m, lam (i.1 + 1) * δ (i.1 + 1) ^ 2))) := by
  have hfac : ∀ M, ∑ c ∈ natBox m M, cycleWeight lam δ m c ^ 2 * poissonPointProb lam m c =
      ∏ i : Fin m, ∑ k ∈ Finset.range M,
        ((1 + δ (i.1 + 1)) ^ k * Real.exp (-lam (i.1 + 1) * δ (i.1 + 1))) ^ 2 *
          (Real.exp (-lam (i.1 + 1)) * lam (i.1 + 1) ^ k / (k.factorial : ℝ)) := fun M => by
    have hprod : ∀ c : Fin m → ℕ,
        cycleWeight lam δ m c ^ 2 * poissonPointProb lam m c =
        ∏ i : Fin m, (((1 + δ (i.1 + 1)) ^ c i * Real.exp (-lam (i.1 + 1) * δ (i.1 + 1))) ^ 2 *
          (Real.exp (-lam (i.1 + 1)) * lam (i.1 + 1) ^ c i / ((c i).factorial : ℝ))) := fun c => by
      simp only [cycleWeight, poissonPointProb, Finset.prod_pow, Finset.prod_mul_distrib]
    simp_rw [hprod, natBox]
    exact Finset.sum_prod_piFinset (Finset.range M) fun (i : Fin m) (k : ℕ) =>
      ((1 + δ (i.1 + 1)) ^ k * Real.exp (-lam (i.1 + 1) * δ (i.1 + 1))) ^ 2 *
        (Real.exp (-lam (i.1 + 1)) * lam (i.1 + 1) ^ k / (k.factorial : ℝ))
  simp_rw [hfac, Real.exp_sum]
  refine tendsto_finsetProd Finset.univ fun i _ => ?_
  let a := lam (i.1 + 1); let d := δ (i.1 + 1)
  have hterm : ∀ k : ℕ,
      ((1 + d) ^ k * Real.exp (-a * d)) ^ 2 * (Real.exp (-a) * a ^ k / (k.factorial : ℝ)) =
      Real.exp (-a * (1 + 2 * d)) * ((a * (1 + d) ^ 2) ^ k / (k.factorial : ℝ)) := fun k => by
    have hexp : Real.exp (-a * d) ^ 2 * Real.exp (-a) = Real.exp (-a * (1 + 2 * d)) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hpow : ((1 + d) ^ k) ^ 2 * a ^ k = (a * (1 + d) ^ 2) ^ k := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 k, mul_comm]
    calc ((1 + d) ^ k * Real.exp (-a * d)) ^ 2 * (Real.exp (-a) * a ^ k / (k.factorial : ℝ))
        = (Real.exp (-a * d) ^ 2 * Real.exp (-a)) * (((1 + d) ^ k) ^ 2 * a ^ k) /
            (k.factorial : ℝ) := by ring
      _ = Real.exp (-a * (1 + 2 * d)) * ((a * (1 + d) ^ 2) ^ k / (k.factorial : ℝ)) := by
          rw [hexp, hpow, mul_div_assoc]
  have hsum : HasSum (fun k : ℕ =>
      ((1 + d) ^ k * Real.exp (-a * d)) ^ 2 * (Real.exp (-a) * a ^ k / (k.factorial : ℝ)))
      (Real.exp (a * d ^ 2)) := by
    simp_rw [hterm]
    have h1 := (NormedSpace.expSeries_div_hasSum_exp (a * (1 + d) ^ 2)).mul_left
      (Real.exp (-a * (1 + 2 * d)))
    rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add] at h1
    convert h1 using 2; ring
  exact hsum.tendsto_sum_nat

/-! ### Section 2: Tilted Bonferroni Identity and Finite-Cutoff `L²` Projection -/

/-- Under `(B2)` and `F_n ≥ 0` a.s., the tilted event expectations
`∫_{X_n^{(m)} = c} F_n dμ_n` converge to `cycleWeight lam δ m c * poissonPointProb lam m c`. -/
private theorem tendsto_setIntegral_prefix_eq {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)}
    {F : ∀ n, Ω n → ℝ} {X : ∀ n, ℕ → Ω n → ℕ} {lam δ : ℕ → ℝ}
    (hF_nn : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ n, 0 ≤ F n ω)
    (hX_meas : ∀ᶠ n in atTop, ∀ ℓ ≥ 1, Measurable (X n ℓ))
    (hB2 : ∀ (m : ℕ) (j : Fin m → ℕ),
      (∀ᶠ n in atTop, Integrable (fun ω =>
        F n ω * ∏ i : Fin m, ((X n (i.1 + 1) ω).descFactorial (j i) : ℝ)) (μ n)) ∧
      Tendsto (fun n => ∫ ω,
        F n ω * ∏ i : Fin m, ((X n (i.1 + 1) ω).descFactorial (j i) : ℝ) ∂μ n)
        atTop (𝓝 (∏ i : Fin m, (lam (i.1 + 1) * (1 + δ (i.1 + 1))) ^ j i)))
    (m : ℕ) (c : Fin m → ℕ) :
    Tendsto (fun n => ∫ ω in {ω | ∀ i : Fin m, X n (i.1 + 1) ω = c i}, F n ω ∂μ n)
      atTop (𝓝 (cycleWeight lam δ m c * poissonPointProb lam m c)) := by
  let μ' : Fin m → ℝ := fun i => lam (i.1 + 1) * (1 + δ (i.1 + 1))
  let C : ℝ := ∏ i : Fin m, μ' i ^ c i / ((c i).factorial : ℝ)
  let S : ℝ := ∑ i : Fin m, μ' i
  have htarget : cycleWeight lam δ m c * poissonPointProb lam m c = C * Real.exp (-S) := by
    have h1 : C * Real.exp (-S) =
        ∏ i : Fin m, Real.exp (-μ' i) * μ' i ^ c i / ((c i).factorial : ℝ) := by
      rw [show Real.exp (-S) = ∏ i : Fin m, Real.exp (-μ' i) by
        simp only [S, ← Finset.sum_neg_distrib, Real.exp_sum], mul_comm, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by ring
    rw [h1, cycleWeight, poissonPointProb, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hexp : Real.exp (-lam (i.1 + 1) * δ (i.1 + 1)) * Real.exp (-lam (i.1 + 1)) =
        Real.exp (-μ' i) := by
      rw [← Real.exp_add]; congr 1; simp only [μ']; ring
    rw [show μ' i ^ c i = lam (i.1 + 1) ^ c i * (1 + δ (i.1 + 1)) ^ c i by
      simp only [μ', mul_pow], ← hexp]
    ring
  rw [htarget]
  let E : ℕ → ℕ → ℝ := fun M n => ∫ ω, F n ω *
    (∑ k ∈ Finset.range (M + 1), (-1 : ℝ) ^ k * bonfTerm m (fun i => X n (i.1 + 1) ω) c k) ∂μ n
  have hF_int : ∀ᶠ n in atTop, Integrable (F n) (μ n) := by
    filter_upwards [(hB2 0 Fin.elim0).1] with n hn
    simpa using hn
  have hE_int : ∀ M, ∀ᶠ n in atTop, Integrable (fun ω => F n ω *
      (∑ k ∈ Finset.range (M + 1),
        (-1 : ℝ) ^ k * bonfTerm m (fun i => X n (i.1 + 1) ω) c k)) (μ n) := by
    intro M
    have hall : ∀ k ∈ Finset.range (M + 1), ∀ r ∈ multiIndex m k,
        ∀ᶠ n in atTop, Integrable (fun ω =>
          F n ω * ∏ i : Fin m, ((X n (i.1 + 1) ω).descFactorial (c i + r i) : ℝ)) (μ n) :=
      fun k _ r _ => (hB2 m (fun i => c i + r i)).1
    have hfin : ∀ᶠ n in atTop, ∀ k ∈ Finset.range (M + 1), ∀ r ∈ multiIndex m k,
        Integrable (fun ω =>
          F n ω * ∏ i : Fin m, ((X n (i.1 + 1) ω).descFactorial (c i + r i) : ℝ)) (μ n) :=
      (Filter.eventually_all_finset _).mpr fun k hk =>
        (Filter.eventually_all_finset _).mpr (hall k hk)
    filter_upwards [hfin] with n hn
    simp_rw [Finset.mul_sum]
    refine integrable_finsetSum _ fun k hk => ?_
    simp_rw [bonfTerm, ← mul_assoc, Finset.mul_sum]
    refine integrable_finsetSum _ fun r hr => ?_
    have heq : (fun ω => F n ω * (-1 : ℝ) ^ k *
        ∏ i : Fin m, ((X n (i.1 + 1) ω).descFactorial (c i + r i) : ℝ) /
          (((c i).factorial : ℝ) * ((r i).factorial : ℝ))) =
        fun ω => ((-1 : ℝ) ^ k / ∏ i : Fin m, ((c i).factorial : ℝ) * ((r i).factorial : ℝ)) *
          (F n ω * ∏ i : Fin m, ((X n (i.1 + 1) ω).descFactorial (c i + r i) : ℝ)) := by
      funext ω; rw [Finset.prod_div_distrib]; ring
    rw [heq]
    exact (hn k hk r hr).const_mul _
  have hE_lim : ∀ M, Tendsto (E M) atTop
      (𝓝 (C * ∑ k ∈ Finset.range (M + 1), (-S) ^ k / (k.factorial : ℝ))) := by
    intro M
    have hE_eq : ∀ᶠ n in atTop, E M n =
        ∑ k ∈ Finset.range (M + 1), ∑ r ∈ multiIndex m k,
          ((-1 : ℝ) ^ k / ∏ i : Fin m, ((c i).factorial : ℝ) * ((r i).factorial : ℝ)) *
            ∫ ω, F n ω * ∏ i : Fin m, ((X n (i.1 + 1) ω).descFactorial (c i + r i) : ℝ) ∂μ n := by
      have hfin : ∀ᶠ n in atTop, ∀ k ∈ Finset.range (M + 1), ∀ r ∈ multiIndex m k,
          Integrable (fun ω =>
            F n ω * ∏ i : Fin m, ((X n (i.1 + 1) ω).descFactorial (c i + r i) : ℝ)) (μ n) :=
        (Filter.eventually_all_finset _).mpr fun k _ =>
          (Filter.eventually_all_finset _).mpr fun r _ => (hB2 m (fun i => c i + r i)).1
      filter_upwards [hfin] with n hn
      simp only [E, bonfTerm, Finset.mul_sum]
      have hterm_int : ∀ k ∈ Finset.range (M + 1), ∀ r ∈ multiIndex m k,
          Integrable (fun ω => F n ω * ((-1 : ℝ) ^ k *
            ∏ i : Fin m, ((X n (i.1 + 1) ω).descFactorial (c i + r i) : ℝ) /
              (((c i).factorial : ℝ) * ((r i).factorial : ℝ)))) (μ n) := fun k hk r hr => by
        have : (fun ω => F n ω * ((-1 : ℝ) ^ k *
            ∏ i : Fin m, ((X n (i.1 + 1) ω).descFactorial (c i + r i) : ℝ) /
              (((c i).factorial : ℝ) * ((r i).factorial : ℝ)))) =
            fun ω => ((-1 : ℝ) ^ k / ∏ i : Fin m, ((c i).factorial : ℝ) * ((r i).factorial : ℝ)) *
              (F n ω * ∏ i : Fin m, ((X n (i.1 + 1) ω).descFactorial (c i + r i) : ℝ)) := by
          funext ω; rw [Finset.prod_div_distrib]; ring
        rw [this]; exact (hn k hk r hr).const_mul _
      rw [integral_finsetSum _ fun k hk => integrable_finsetSum _ (hterm_int k hk)]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [integral_finsetSum _ (hterm_int k hk)]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      dsimp only; rw [Finset.prod_div_distrib]; ring
    have hlim_eq : C * ∑ k ∈ Finset.range (M + 1), (-S) ^ k / (k.factorial : ℝ) =
        ∑ k ∈ Finset.range (M + 1), ∑ r ∈ multiIndex m k,
          ((-1 : ℝ) ^ k / ∏ i : Fin m, ((c i).factorial : ℝ) * ((r i).factorial : ℝ)) *
            ∏ i : Fin m, μ' i ^ (c i + r i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hmult := sum_multiIndex_prod_pow_div_factorial m k μ'
      rw [show (-S) ^ k = (-1 : ℝ) ^ k * S ^ k by rw [neg_eq_neg_one_mul, mul_pow],
        mul_div_assoc, ← hmult, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [C, pow_add, Finset.prod_mul_distrib, Finset.prod_div_distrib]
      ring
    rw [hlim_eq]
    refine (tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun r _ =>
      ((hB2 m (fun i => c i + r i)).2.const_mul _)).congr' ?_
    filter_upwards [hE_eq] with n hn; exact hn.symm
  have h2K1 : Tendsto (fun K : ℕ => 2 * K + 1) atTop atTop :=
    Filter.tendsto_atTop_mono (fun K => show K ≤ 2 * K + 1 by omega) Filter.tendsto_id
  have h2K : Tendsto (fun K : ℕ => 2 * K) atTop atTop :=
    Filter.tendsto_atTop_mono (fun K => show K ≤ 2 * K by omega) Filter.tendsto_id
  refine tendsto_of_sandwich_sequences
    (low := fun K => E (2 * K + 1)) (high := fun K => E (2 * K))
    (a := fun K => C * ∑ k ∈ Finset.range (2 * K + 1 + 1), (-S) ^ k / (k.factorial : ℝ))
    (b := fun K => C * ∑ k ∈ Finset.range (2 * K + 1), (-S) ^ k / (k.factorial : ℝ))
    (fun K => ?_) (fun K => hE_lim (2 * K + 1)) (fun K => hE_lim (2 * K))
    (((tendsto_exp_partial_sum (-S)).comp h2K1).const_mul C)
    (((tendsto_exp_partial_sum (-S)).comp h2K).const_mul C)
  filter_upwards [hF_nn, hX_meas, hF_int, hE_int (2 * K + 1), hE_int (2 * K)] with
    n hnn hXm hFi hlo hhi
  let A : Set (Ω n) := {ω | ∀ i : Fin m, X n (i.1 + 1) ω = c i}
  have hS_meas : MeasurableSet A := by
    rw [show A = ⋂ i : Fin m, X n (i.1 + 1) ⁻¹' {c i} by ext; simp [A]]
    exact MeasurableSet.iInter fun i =>
      (hXm (i.1 + 1) (Nat.succ_le_succ (Nat.zero_le _))) (measurableSet_singleton (c i))
  have hind_fn : (fun ω =>
      F n ω * (if (fun i : Fin m => X n (i.1 + 1) ω) = c then (1 : ℝ) else 0)) =
      A.indicator (F n) := by
    funext ω; by_cases h : ω ∈ A
    · have heq : (fun i : Fin m => X n (i.1 + 1) ω) = c := funext h
      simp [Set.indicator_of_mem h, heq]
    · have hne : (fun i : Fin m => X n (i.1 + 1) ω) ≠ c := fun heq => h (congrFun heq)
      simp [Set.indicator_of_notMem h, hne]
  have hind : ∫ ω in A, F n ω ∂μ n =
      ∫ ω, F n ω * (if (fun i : Fin m => X n (i.1 + 1) ω) = c then (1 : ℝ) else 0) ∂μ n := by
    rw [← integral_indicator hS_meas, hind_fn]
  have hind_int : Integrable (fun ω =>
      F n ω * (if (fun i : Fin m => X n (i.1 + 1) ω) = c then (1 : ℝ) else 0)) (μ n) :=
    hind_fn ▸ hFi.indicator hS_meas
  change E (2 * K + 1) n ≤ ∫ ω in A, F n ω ∂μ n ∧ ∫ ω in A, F n ω ∂μ n ≤ E (2 * K) n
  rw [hind]
  refine ⟨integral_mono_ae hlo hind_int (hnn.mono fun ω hω =>
      mul_le_mul_of_nonneg_left (bonferroni_bounds_indicator m _ c K).1 hω),
    integral_mono_ae hind_int hhi (hnn.mono fun ω hω =>
      mul_le_mul_of_nonneg_left (bonferroni_bounds_indicator m _ c K).2 hω)⟩

/-- Finite-cutoff `L²` approximation: for any prefix length `m` and finite box `B`, truncating
`cycleWeight lam δ m (X_n^{(m)})` to `B` leaves asymptotic `L²` error at most
`exp(∑_{ℓ≥1} λ_ℓ δ_ℓ²) - ∑_{c ∈ B} w_m(c)² p_m(c)`. -/
private theorem eventually_integral_sub_cutoff_sq_le {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {F : ∀ n, Ω n → ℝ} {X : ∀ n, ℕ → Ω n → ℕ} {lam δ : ℕ → ℝ}
    (hF_nn : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ n, 0 ≤ F n ω)
    (hX_meas : ∀ᶠ n in atTop, ∀ ℓ ≥ 1, Measurable (X n ℓ))
    (hB1 : ∀ (m : ℕ) (c : Fin m → ℕ),
      Tendsto (fun n => (μ n).real {ω | ∀ i : Fin m, X n (i.1 + 1) ω = c i})
        atTop (𝓝 (poissonPointProb lam m c)))
    (hB2 : ∀ (m : ℕ) (j : Fin m → ℕ),
      (∀ᶠ n in atTop, Integrable (fun ω =>
        F n ω * ∏ i : Fin m, ((X n (i.1 + 1) ω).descFactorial (j i) : ℝ)) (μ n)) ∧
      Tendsto (fun n => ∫ ω,
        F n ω * ∏ i : Fin m, ((X n (i.1 + 1) ω).descFactorial (j i) : ℝ) ∂μ n)
        atTop (𝓝 (∏ i : Fin m, (lam (i.1 + 1) * (1 + δ (i.1 + 1))) ^ j i)))
    (hB4 : (∀ᶠ n in atTop, Integrable (fun ω => (F n ω) ^ 2) (μ n)) ∧
      ∀ ε > 0, ∀ᶠ n in atTop,
        ∫ ω, (F n ω) ^ 2 ∂μ n ≤ Real.exp (∑' k : ℕ, lam (k + 1) * δ (k + 1) ^ 2) + ε)
    (m : ℕ) (B : Finset (Fin m → ℕ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      ∫ ω, (F n ω - if (fun i : Fin m => X n (i.1 + 1) ω) ∈ B then
          cycleWeight lam δ m (fun i : Fin m => X n (i.1 + 1) ω) else 0) ^ 2 ∂μ n ≤
        Real.exp (∑' k : ℕ, lam (k + 1) * δ (k + 1) ^ 2) -
          ∑ c ∈ B, cycleWeight lam δ m c ^ 2 * poissonPointProb lam m c + ε := by
  classical
  let A : ∀ n, (Fin m → ℕ) → Set (Ω n) := fun n c => {ω | ∀ i : Fin m, X n (i.1 + 1) ω = c i}
  let U : ∀ n, Ω n → ℝ := fun n ω =>
    if (fun i : Fin m => X n (i.1 + 1) ω) ∈ B then
      cycleWeight lam δ m (fun i : Fin m => X n (i.1 + 1) ω) else 0
  have hF_int : ∀ᶠ n in atTop, Integrable (F n) (μ n) := by
    filter_upwards [(hB2 0 Fin.elim0).1] with n hn; simpa using hn
  have hcross_lim : Tendsto (fun n =>
      -2 * ∑ c ∈ B, cycleWeight lam δ m c * ∫ ω in A n c, F n ω ∂μ n +
        ∑ c ∈ B, cycleWeight lam δ m c ^ 2 * (μ n).real (A n c)) atTop
      (𝓝 (-∑ c ∈ B, cycleWeight lam δ m c ^ 2 * poissonPointProb lam m c)) := by
    have h1 := (tendsto_finsetSum B fun c _ =>
      (tendsto_setIntegral_prefix_eq hF_nn hX_meas hB2 m c).const_mul
        (cycleWeight lam δ m c)).const_mul (-2 : ℝ)
    have h2 := tendsto_finsetSum B fun c _ =>
      (hB1 m c).const_mul (cycleWeight lam δ m c ^ 2)
    have hsum_eq : -2 * ∑ c ∈ B, cycleWeight lam δ m c *
          (cycleWeight lam δ m c * poissonPointProb lam m c) +
        ∑ c ∈ B, cycleWeight lam δ m c ^ 2 * poissonPointProb lam m c =
        -∑ c ∈ B, cycleWeight lam δ m c ^ 2 * poissonPointProb lam m c := by
      have hterm : ∀ c ∈ B, cycleWeight lam δ m c *
          (cycleWeight lam δ m c * poissonPointProb lam m c) =
          cycleWeight lam δ m c ^ 2 * poissonPointProb lam m c := fun c _ => by ring
      rw [Finset.sum_congr rfl hterm]; ring
    exact hsum_eq ▸ h1.add h2
  have hcross_ev : ∀ᶠ n in atTop,
      -2 * ∑ c ∈ B, cycleWeight lam δ m c * ∫ ω in A n c, F n ω ∂μ n +
        ∑ c ∈ B, cycleWeight lam δ m c ^ 2 * (μ n).real (A n c) ≤
      -∑ c ∈ B, cycleWeight lam δ m c ^ 2 * poissonPointProb lam m c + ε / 2 :=
    hcross_lim.eventually (ge_mem_nhds (lt_add_of_pos_right _ (half_pos hε)))
  filter_upwards [hX_meas, hF_int, hB4.1, hB4.2 (ε / 2) (half_pos hε), hcross_ev] with
    n hXm hFi hF2i hF2_le hcross_le
  have hA_meas : ∀ c : Fin m → ℕ, MeasurableSet (A n c) := fun c => by
    rw [show A n c = ⋂ i : Fin m, X n (i.1 + 1) ⁻¹' {c i} by ext; simp [A]]
    exact MeasurableSet.iInter fun i =>
      (hXm (i.1 + 1) (Nat.succ_le_succ (Nat.zero_le _))) (measurableSet_singleton (c i))
  have hFU_eq : (fun ω => F n ω * U n ω) =
      fun ω => ∑ c ∈ B, (A n c).indicator (fun ω' => cycleWeight lam δ m c * F n ω') ω := by
    funext ω; by_cases hBmem : (fun i : Fin m => X n (i.1 + 1) ω) ∈ B
    · have hmem : ω ∈ A n (fun i : Fin m => X n (i.1 + 1) ω) := fun _ => rfl
      rw [Finset.sum_eq_single (fun i : Fin m => X n (i.1 + 1) ω)]
      · simp only [U, hBmem, ↓reduceIte, Set.indicator_of_mem hmem]; ring
      · intro c _ hne
        have hnot : ω ∉ A n c := fun h => hne (funext h).symm
        exact Set.indicator_of_notMem hnot _
      · intro hnot; exact absurd hBmem hnot
    · simp only [U, hBmem, ↓reduceIte, mul_zero]
      exact (Finset.sum_eq_zero fun c hc => Set.indicator_of_notMem
        (fun h => hBmem (by simpa [show (fun i : Fin m => X n (i.1 + 1) ω) = c from funext h]
          using hc)) _).symm
  have hU2_eq : (fun ω => (U n ω) ^ 2) =
      fun ω => ∑ c ∈ B, (A n c).indicator (fun _ => cycleWeight lam δ m c ^ 2) ω := by
    funext ω; by_cases hBmem : (fun i : Fin m => X n (i.1 + 1) ω) ∈ B
    · have hmem : ω ∈ A n (fun i : Fin m => X n (i.1 + 1) ω) := fun _ => rfl
      rw [Finset.sum_eq_single (fun i : Fin m => X n (i.1 + 1) ω)]
      · simp only [U, hBmem, ↓reduceIte, Set.indicator_of_mem hmem]
      · intro c _ hne
        have hnot : ω ∉ A n c := fun h => hne (funext h).symm
        exact Set.indicator_of_notMem hnot _
      · intro hnot; exact absurd hBmem hnot
    · simp only [U, hBmem, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact (Finset.sum_eq_zero fun c hc => Set.indicator_of_notMem
        (fun h => hBmem (by simpa [show (fun i : Fin m => X n (i.1 + 1) ω) = c from funext h]
          using hc)) _).symm
  have hFU_int : Integrable (fun ω => F n ω * U n ω) (μ n) := by
    rw [hFU_eq]
    exact integrable_finsetSum B fun c _ => (hFi.const_mul _).indicator (hA_meas c)
  have hU2_int : Integrable (fun ω => (U n ω) ^ 2) (μ n) := by
    rw [hU2_eq]
    exact integrable_finsetSum B fun c _ => (integrable_const _).indicator (hA_meas c)
  have hFU_val : ∫ ω, F n ω * U n ω ∂μ n =
      ∑ c ∈ B, cycleWeight lam δ m c * ∫ ω in A n c, F n ω ∂μ n := by
    rw [hFU_eq, integral_finsetSum B fun c _ => (hFi.const_mul _).indicator (hA_meas c)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [integral_indicator (hA_meas c), integral_const_mul]
  have hU2_val : ∫ ω, (U n ω) ^ 2 ∂μ n =
      ∑ c ∈ B, cycleWeight lam δ m c ^ 2 * (μ n).real (A n c) := by
    rw [hU2_eq, integral_finsetSum B fun c _ => (integrable_const _).indicator (hA_meas c)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [integral_indicator_const _ (hA_meas c), smul_eq_mul, mul_comm]
  have hexp : ∫ ω, (F n ω - U n ω) ^ 2 ∂μ n =
      (∫ ω, (F n ω) ^ 2 ∂μ n) - 2 * (∫ ω, F n ω * U n ω ∂μ n) + ∫ ω, (U n ω) ^ 2 ∂μ n := by
    have hpt : (fun ω => (F n ω - U n ω) ^ 2) =
        fun ω => ((F n ω) ^ 2 - 2 * (F n ω * U n ω)) + (U n ω) ^ 2 := funext fun ω => by ring
    have h2 := integral_add (hF2i.sub (hFU_int.const_mul 2)) hU2_int
    dsimp only [Pi.sub_apply] at h2
    rw [hpt, h2, integral_sub hF2i (hFU_int.const_mul 2), integral_const_mul]
  change ∫ ω, (F n ω - U n ω) ^ 2 ∂μ n ≤ _
  rw [hexp, hFU_val, hU2_val]
  linarith

/-- Nonnegativity of `1 + δ ℓ` for all `ℓ ≥ 1` follows automatically from `(B2)`, `F_n ≥ 0` a.s.,
and `lam ℓ > 0`. -/
theorem one_add_delta_nonneg_of_B2 {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)}
    {F : ∀ n, Ω n → ℝ} {X : ∀ n, ℕ → Ω n → ℕ} {lam δ : ℕ → ℝ}
    (hlam : ∀ ℓ ≥ 1, 0 < lam ℓ)
    (hF_nn : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ n, 0 ≤ F n ω)
    (hB2 : ∀ (m : ℕ) (j : Fin m → ℕ),
      (∀ᶠ n in atTop, Integrable (fun ω =>
        F n ω * ∏ i : Fin m, ((X n (i.1 + 1) ω).descFactorial (j i) : ℝ)) (μ n)) ∧
      Tendsto (fun n => ∫ ω,
        F n ω * ∏ i : Fin m, ((X n (i.1 + 1) ω).descFactorial (j i) : ℝ) ∂μ n)
        atTop (𝓝 (∏ i : Fin m, (lam (i.1 + 1) * (1 + δ (i.1 + 1))) ^ j i)))
    {ℓ : ℕ} (hℓ : ℓ ≥ 1) : 0 ≤ 1 + δ ℓ := by
  let i₀ : Fin ℓ := ⟨ℓ - 1, by omega⟩
  let j : Fin ℓ → ℕ := fun i => if i = i₀ then 1 else 0
  have hprod : ∏ i : Fin ℓ, (lam (i.1 + 1) * (1 + δ (i.1 + 1))) ^ j i = lam ℓ * (1 + δ ℓ) := by
    rw [Finset.prod_eq_single i₀]
    · have hi₀ : i₀.1 + 1 = ℓ := by simp [i₀]; omega
      simp [j, hi₀]
    · intro i _ hne; simp [j, hne]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have hlim := (hB2 ℓ j).2
  rw [hprod] at hlim
  have hge : 0 ≤ lam ℓ * (1 + δ ℓ) := ge_of_tendsto hlim (hF_nn.mono fun n hnn =>
    integral_nonneg_of_ae (hnn.mono fun ω hω => mul_nonneg hω
      (Finset.prod_nonneg fun i _ => Nat.cast_nonneg _)))
  exact nonneg_of_mul_nonneg_right hge (hlam ℓ hℓ)

/-- Real-line well-definedness, nonnegativity, and conditional positivity of the random cycle
product `W`, obtained directly from `cycle_product_well_defined_and_nonvanishing` on `⊤ : Opens ℂ`.
-/
theorem real_cycle_product_well_defined_and_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (lam δ : ℕ → ℝ)
    (hlam : ∀ ℓ ≥ 1, 0 ≤ lam ℓ) (hδ_ge : ∀ ℓ ≥ 1, 0 ≤ 1 + δ ℓ)
    (hsum : Summable (fun k : ℕ => lam (k + 1) * δ (k + 1) ^ 2))
    (Z : ℕ → Ω → ℕ) (hZ_meas : ∀ ℓ ≥ 1, Measurable (Z ℓ))
    (hZ_indep : iIndepFun (fun k => Z (k + 1)) P)
    (hZ_law : ∀ ℓ ≥ 1, HasLaw (Z ℓ) (poissonMeasure (Real.toNNReal (lam ℓ))) P) :
    ∃ W : Ω → ℝ, Measurable W ∧
      (∀ᵐ ω ∂P, Tendsto (fun N => realCycleProductPartial lam δ Z N ω) atTop (𝓝 (W ω))) ∧
      (∀ᵐ ω ∂P, 0 ≤ W ω) ∧
      ((∀ ℓ ≥ 3, 1 + δ ℓ ≠ 0) → ∀ᵐ ω ∂P, Z 1 ω = 0 ∧ Z 2 ω = 0 → 0 < W ω) := by
  let δc : ℕ → ℂ → ℂ := fun ℓ _ => (δ ℓ : ℂ)
  have hδc : ∀ ℓ ≥ 1, DifferentiableOn ℂ (δc ℓ) (⊤ : Opens ℂ) :=
    fun _ _ => differentiableOn_const _
  have hsum' : Summable (fun ℓ : ℕ => lam ℓ * δ ℓ ^ 2) := (summable_nat_add_iff 1).1 hsum
  have hB3 : ∀ K ⊆ ((⊤ : Opens ℂ) : Set ℂ), IsCompact K →
      Summable (fun ℓ => lam ℓ * (compactSupNorm K (δc ℓ)) ^ 2) := by
    intro K _ hK
    refine (summable_nat_add_iff 1).1 (Summable.of_nonneg_of_le
      (fun k => mul_nonneg (hlam (k + 1) (Nat.succ_le_succ (Nat.zero_le k))) (sq_nonneg _))
      (fun k => ?_) hsum)
    have hsup : compactSupNorm K (δc (k + 1)) ≤ |δ (k + 1)| :=
      (compactSupNorm_le_iff hK continuousOn_const (abs_nonneg _)).mpr fun _ _ => by
        simp
    have hsq : compactSupNorm K (δc (k + 1)) ^ 2 ≤ δ (k + 1) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (compactSupNorm_nonneg K (δc (k + 1))) hsup 2
    exact mul_le_mul_of_nonneg_left hsq (hlam (k + 1) (Nat.succ_le_succ (Nat.zero_le k)))
  obtain ⟨Wh, hWh_meas, hWh_ae, hWh_nz⟩ := cycle_product_well_defined_and_nonvanishing
    (⊤ : Opens ℂ) lam hlam δc hδc hB3 Z hZ_meas hZ_indep hZ_law
  let W : Ω → ℝ := fun ω => (extend (Wh ω) 0).re
  have hW_meas : Measurable W :=
    Complex.continuous_re.measurable.comp
      ((continuous_extend_eval_holo ⊤ 0).measurable.comp hWh_meas)
  have hpartial_eq : ∀ N ω,
      extend (cycleProductPartial ⊤ lam δc hδc Z N ω) 0 =
        ((realCycleProductPartial lam δ Z N ω : ℝ) : ℂ) := fun N ω => by
    rw [extend_cycleProductPartial ⊤ lam δc hδc Z N ω (Set.mem_univ 0), realCycleProductPartial]
    push_cast
    refine Finset.prod_congr rfl fun k _ => ?_
    simp [δc]
  have hW_lim : ∀ᵐ ω ∂P,
      Tendsto (fun N => realCycleProductPartial lam δ Z N ω) atTop (𝓝 (W ω)) :=
    hWh_ae.mono fun ω hω => by
      have h0 := (continuous_extend_eval_holo ⊤ 0).continuousAt.tendsto.comp hω
      have hre := Complex.continuous_re.continuousAt.tendsto.comp h0
      simpa [Function.comp_def, hpartial_eq, W] using hre
  have hW_im : ∀ᵐ ω ∂P, (extend (Wh ω) 0).im = 0 :=
    hWh_ae.mono fun ω hω => by
      have h0 := (continuous_extend_eval_holo ⊤ 0).continuousAt.tendsto.comp hω
      have him := Complex.continuous_im.continuousAt.tendsto.comp h0
      have hconst : (fun N => (extend (cycleProductPartial ⊤ lam δc hδc Z N ω) 0).im) =
          fun _ => (0 : ℝ) := funext fun N => by rw [hpartial_eq]; simp
      simp only [Function.comp_def] at him
      rw [hconst] at him
      exact tendsto_nhds_unique him tendsto_const_nhds
  have hW_nn : ∀ᵐ ω ∂P, 0 ≤ W ω := hW_lim.mono fun ω hω =>
    ge_of_tendsto hω (Eventually.of_forall fun N =>
      Finset.prod_nonneg fun k _ => mul_nonneg
        (pow_nonneg (hδ_ge (k + 1) (Nat.succ_le_succ (Nat.zero_le k))) _) (Real.exp_pos _).le)
  refine ⟨W, hW_meas, hW_lim, hW_nn, fun hnz => ?_⟩
  have hnz_c : ∀ ℓ ≥ 3, ∀ z ∈ ((⊤ : Opens ℂ) : Set ℂ), 1 + δc ℓ z ≠ 0 := fun ℓ hℓ _ _ => by
    change (1 : ℂ) + (δ ℓ : ℂ) ≠ 0
    exact_mod_cast hnz ℓ hℓ
  filter_upwards [hW_nn, hW_im, hWh_nz hnz_c] with ω hnn him hne hZ12
  refine lt_of_le_of_ne hnn fun h0 => hne hZ12 0 (Set.mem_univ 0) ?_
  exact Complex.ext (by simpa [W] using h0.symm) him

private theorem exists_uniform_delta_on_box {k : ℕ} (g : (ℝ × (Fin k → ℕ)) →ᵇ ℝ)
    (K₀ : Finset (Fin k → ℕ)) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ R / 2 ∧
      ∀ c ∈ K₀, ∀ x ∈ Set.Icc (-R) R, ∀ y ∈ Set.Icc (-R) R,
        |x - y| < δ → |g (x, c) - g (y, c)| < ε := by
  classical
  induction K₀ using Finset.induction_on with
  | empty => exact ⟨R / 2, half_pos hR, le_rfl, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert c s _ ih =>
    obtain ⟨δ₁, hδ₁, hδ₁R, hs⟩ := ih
    have huc := (isCompact_Icc (a := -R) (b := R)).uniformContinuousOn_of_continuous
      (g.continuous.comp (continuous_id.prodMk (continuous_const (y := c)))).continuousOn
    obtain ⟨δ₂, hδ₂, hc⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, (min_le_left _ _).trans hδ₁R,
      fun c' hc' x hx y hy hxy => ?_⟩
    rcases Finset.mem_insert.mp hc' with rfl | hmem
    · simpa [Real.dist_eq] using hc x hx y hy
        (by simpa [Real.dist_eq] using lt_of_lt_of_le hxy (min_le_right _ _))
    · exact hs c' hmem x hx y hy (lt_of_lt_of_le hxy (min_le_left _ _))

private theorem abs_integral_sub_le_of_bad_event {α : Type*} [MeasurableSpace α]
    {Q : Measure α} [IsProbabilityMeasure Q] {f₁ f₂ : α → ℝ} {bad : Set α} {a b : ℝ}
    (ha : 0 ≤ a) (h1 : Integrable f₁ Q) (h2 : Integrable f₂ Q) (hbm : MeasurableSet bad)
    (hgood : ∀ ω, ω ∉ bad → |f₁ ω - f₂ ω| ≤ a) (hall : ∀ ω, |f₁ ω - f₂ ω| ≤ b) :
    |∫ ω, f₁ ω ∂Q - ∫ ω, f₂ ω ∂Q| ≤ a + b * Q.real bad := by
  have hpt : ∀ ω, |f₁ ω - f₂ ω| ≤ a + bad.indicator (fun _ => b) ω := fun ω => by
    by_cases hω : ω ∈ bad
    · rw [Set.indicator_of_mem hω]; linarith [hall ω]
    · rw [Set.indicator_of_notMem hω, add_zero]; exact hgood ω hω
  calc |∫ ω, f₁ ω ∂Q - ∫ ω, f₂ ω ∂Q|
      = ‖∫ ω, (f₁ ω - f₂ ω) ∂Q‖ := by rw [← integral_sub h1 h2, Real.norm_eq_abs]
    _ ≤ ∫ ω, ‖f₁ ω - f₂ ω‖ ∂Q := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, (a + bad.indicator (fun _ => b) ω) ∂Q :=
        integral_mono (h1.sub h2).norm
          ((integrable_const _).add ((integrable_const _).indicator hbm))
          fun ω => by simpa [Real.norm_eq_abs] using hpt ω
    _ = a + b * Q.real bad := by
        rw [integral_add (integrable_const _) ((integrable_const _).indicator hbm),
          integral_const, probReal_univ, one_smul, integral_indicator_const _ hbm, smul_eq_mul,
          mul_comm]

/-- **Theorem 3.6 (Real-line small subgraph conditioning, `thm:janson-ssc`).**
Under `(B1)`, `(B2)`, `(B4)`, `F_n ≥ 0` a.s., `λ_ℓ > 0`, and `∑_{ℓ≥1} λ_ℓ δ_ℓ² < ∞`, for every
prefix length `k` and every bounded continuous test function `g : (ℝ × (Fin k → ℕ)) →ᵇ ℝ`,
`E[g(F_n, X_{1,n}, …, X_{k,n})] → E[g(W, Z_1, …, Z_k)]`. -/
theorem janson_small_subgraph_conditioning {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {F : ∀ n, Ω n → ℝ} {X : ∀ n, ℕ → Ω n → ℕ} {lam δ : ℕ → ℝ}
    (hlam : ∀ ℓ ≥ 1, 0 < lam ℓ)
    (hF_meas : ∀ᶠ n in atTop, Measurable (F n))
    (hF_nn : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ n, 0 ≤ F n ω)
    (hX_meas : ∀ᶠ n in atTop, ∀ ℓ ≥ 1, Measurable (X n ℓ))
    (hB1 : ∀ (m : ℕ) (c : Fin m → ℕ),
      Tendsto (fun n => (μ n).real {ω | ∀ i : Fin m, X n (i.1 + 1) ω = c i})
        atTop (𝓝 (poissonPointProb lam m c)))
    (hB2 : ∀ (m : ℕ) (j : Fin m → ℕ),
      (∀ᶠ n in atTop, Integrable (fun ω =>
        F n ω * ∏ i : Fin m, ((X n (i.1 + 1) ω).descFactorial (j i) : ℝ)) (μ n)) ∧
      Tendsto (fun n => ∫ ω,
        F n ω * ∏ i : Fin m, ((X n (i.1 + 1) ω).descFactorial (j i) : ℝ) ∂μ n)
        atTop (𝓝 (∏ i : Fin m, (lam (i.1 + 1) * (1 + δ (i.1 + 1))) ^ j i)))
    (hsum : Summable (fun k : ℕ => lam (k + 1) * δ (k + 1) ^ 2))
    (hB4 : (∀ᶠ n in atTop, Integrable (fun ω => (F n ω) ^ 2) (μ n)) ∧
      ∀ ε > 0, ∀ᶠ n in atTop,
        ∫ ω, (F n ω) ^ 2 ∂μ n ≤ Real.exp (∑' k : ℕ, lam (k + 1) * δ (k + 1) ^ 2) + ε)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : ℕ → Ω' → ℕ} (hZ_meas : ∀ ℓ ≥ 1, Measurable (Z ℓ))
    (hZ_indep : iIndepFun (fun k => Z (k + 1)) P')
    (hZ_law : ∀ ℓ ≥ 1, HasLaw (Z ℓ) (poissonMeasure (Real.toNNReal (lam ℓ))) P')
    {W : Ω' → ℝ} (hW_meas : Measurable W)
    (hW_lim : ∀ᵐ ω ∂P', Tendsto (fun N => realCycleProductPartial lam δ Z N ω) atTop (𝓝 (W ω)))
    (k : ℕ) (g : (ℝ × (Fin k → ℕ)) →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, g (F n ω, fun i : Fin k => X n (i.1 + 1) ω) ∂μ n) atTop
      (𝓝 (∫ ω, g (W ω, fun i : Fin k => Z (i.1 + 1) ω) ∂P')) := by
  classical
  have hlam0 : ∀ ℓ ≥ 1, 0 ≤ lam ℓ := fun ℓ hℓ => (hlam ℓ hℓ).le
  rw [Metric.tendsto_nhds]; intro ε hε
  let Mg : ℝ := ‖g‖ + 1; have hMg : 0 < Mg := by positivity
  have hg_le : ∀ p, |g p| ≤ Mg := fun p => (g.norm_coe_le_norm p).trans (by linarith)
  let η : ℝ := ε / (24 * Mg); have hη : 0 < η := by positivity
  let S_inf : ℝ := ∑' j : ℕ, lam (j + 1) * δ (j + 1) ^ 2
  -- Step 1: Choose `K₀ = natBox k M₀` so `P'(Z^{(k)} ∉ K₀) < η`.
  obtain ⟨M₀, hM₀⟩ := ((tendsto_sum_natBox_poissonPointProb hlam0 k).eventually
    (lt_mem_nhds (show 1 - η < 1 by linarith))).exists
  let K₀ : Finset (Fin k → ℕ) := natBox k M₀
  -- Step 2: Choose `R > 0` so `P'(|W| > R/2) < η` and `(exp S_inf + 1) / (R/2)^2 < η`.
  have hW_tail : Tendsto (fun r : ℕ => P' {ω | (r : ℝ) / 2 < |W ω|}) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop (μ := P')
      (s := fun r : ℕ => {ω | (r : ℝ) / 2 < |W ω|})
      (fun r => (measurableSet_lt measurable_const hW_meas.norm).nullMeasurableSet)
      (fun _ _ hr _ hω => lt_of_le_of_lt (div_le_div_of_nonneg_right (Nat.cast_le.mpr hr)
        (by norm_num : (0 : ℝ) ≤ 2)) hω) ⟨0, measure_ne_top P' _⟩
    have hempty : (⋂ r : ℕ, {ω | (r : ℝ) / 2 < |W ω|}) = ∅ := by
      ext ω; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_forall, not_lt]
      obtain ⟨r, hr⟩ := exists_nat_gt (2 * |W ω|); exact ⟨r, by linarith⟩
    simpa [Function.comp_def, hempty] using ht
  have hW_tail_real : Tendsto (fun r : ℕ => P'.real {ω | (r : ℝ) / 2 < |W ω|}) atTop (𝓝 0) := by
    simpa [Function.comp_def, Measure.real] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hW_tail
  obtain ⟨r₁, hr₁⟩ := ((hW_tail_real.eventually (gt_mem_nhds hη)).and
    (Filter.eventually_atTop.mpr
      ⟨Nat.ceil (2 * Real.sqrt ((Real.exp S_inf + 1) / η)) + 1, fun r hr => hr⟩)).exists
  let R : ℝ := max (r₁ : ℝ) 2; have hR_pos : 0 < R := by positivity
  have hW_R : P'.real {ω | R / 2 < |W ω|} < η := by
    have hsub : {ω | R / 2 < |W ω|} ⊆ {ω | (r₁ : ℝ) / 2 < |W ω|} :=
      fun _ hω => lt_of_le_of_lt (div_le_div_of_nonneg_right (le_max_left _ _)
        (by norm_num : (0 : ℝ) ≤ 2)) hω
    exact (measureReal_mono hsub).trans_lt hr₁.1
  have hF_R_const : (Real.exp S_inf + 1) / (R / 2) ^ 2 < η := by
    have hr1_gt : 2 * Real.sqrt ((Real.exp S_inf + 1) / η) < (r₁ : ℝ) := by
      have hceil : 2 * Real.sqrt ((Real.exp S_inf + 1) / η) ≤
          (Nat.ceil (2 * Real.sqrt ((Real.exp S_inf + 1) / η)) : ℝ) := Nat.le_ceil _
      have : (Nat.ceil (2 * Real.sqrt ((Real.exp S_inf + 1) / η)) : ℝ) + 1 ≤ (r₁ : ℝ) := by
        exact_mod_cast hr₁.2
      linarith
    have hR2 : Real.sqrt ((Real.exp S_inf + 1) / η) < R / 2 := by
      have : (r₁ : ℝ) ≤ R := le_max_left _ _; linarith
    have hsq : (Real.exp S_inf + 1) / η < (R / 2) ^ 2 := by
      have := pow_lt_pow_left₀ hR2 (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (by positivity)] at this
    rw [div_lt_iff₀ (sq_pos_of_pos (half_pos hR_pos))]
    rw [div_lt_iff₀ hη] at hsq; linarith
  -- Step 3: Uniform continuity `δ_u` of `g` on `[-R, R] × K₀`.
  obtain ⟨δu, hδu_pos, hδu_R, huc⟩ := exists_uniform_delta_on_box g K₀ hR_pos
    (show 0 < ε / 10 by positivity)
  -- Step 4: Choose `m ≥ k` so `exp S_inf - exp S_m < δu^2 * η / 2` and `P'(|W_m - W| ≥ δu) < η`.
  have hSm_lim : Tendsto (fun m : ℕ =>
      Real.exp (∑ i : Fin m, lam (i.1 + 1) * δ (i.1 + 1) ^ 2)) atTop (𝓝 (Real.exp S_inf)) := by
    have hsum_eq : (fun m : ℕ => ∑ i : Fin m, lam (i.1 + 1) * δ (i.1 + 1) ^ 2) =
        fun m => ∑ j ∈ Finset.range m, lam (j + 1) * δ (j + 1) ^ 2 :=
      funext fun m => Fin.sum_univ_eq_sum_range (fun j => lam (j + 1) * δ (j + 1) ^ 2) m
    have hsum_lim : Tendsto (fun m : ℕ => ∑ i : Fin m, lam (i.1 + 1) * δ (i.1 + 1) ^ 2)
        atTop (𝓝 S_inf) := hsum_eq ▸ hsum.hasSum.tendsto_sum_nat
    exact (Real.continuous_exp.tendsto S_inf).comp hsum_lim
  have hWm_prob : Tendsto (fun m : ℕ =>
      P' {ω | δu ≤ |realCycleProductPartial lam δ Z m ω - W ω|}) atTop (𝓝 0) := by
    let T : ℕ → Set Ω' := fun N =>
      ⋃ m ≥ N, {ω | δu ≤ |realCycleProductPartial lam δ Z m ω - W ω|}
    have hT_meas : ∀ N, MeasurableSet (T N) := fun N =>
      MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ =>
        measurableSet_le measurable_const
          (((Finset.measurable_prod (Finset.range m) fun j _ =>
            ((measurable_of_countable (fun n : ℕ => (1 + δ (j + 1)) ^ n)).comp
              (hZ_meas (j + 1) (Nat.succ_le_succ (Nat.zero_le j)))).mul
                measurable_const).sub hW_meas).norm)
    have hT_lim : Tendsto (fun N => P' (T N)) atTop (𝓝 (P' (⋂ N, T N))) :=
      tendsto_measure_iInter_atTop (fun N => (hT_meas N).nullMeasurableSet)
        (fun _ _ hMN _ hω => by
          rcases Set.mem_iUnion₂.mp hω with ⟨m, hm, h⟩
          exact Set.mem_iUnion₂.mpr ⟨m, hMN.trans hm, h⟩)
        ⟨0, measure_ne_top P' _⟩
    have hInter_zero : P' (⋂ N, T N) = 0 := by
      have hsub : (⋂ N, T N) ⊆
          {ω | ¬ Tendsto (fun N => realCycleProductPartial lam δ Z N ω) atTop (𝓝 (W ω))} := by
        intro ω hω hlim
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
          ((Metric.tendsto_nhds.mp hlim) δu hδu_pos)
        obtain ⟨m, hmN, hge⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hω N)
        have hge' : δu ≤ |realCycleProductPartial lam δ Z m ω - W ω| := hge
        have hlt : |realCycleProductPartial lam δ Z m ω - W ω| < δu := by
          simpa [Real.dist_eq] using hN m hmN
        linarith
      exact measure_mono_null hsub (ae_iff.mp hW_lim)
    rw [hInter_zero] at hT_lim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT_lim
      (fun _ => bot_le)
      (fun m => measure_mono (fun ω hω => Set.mem_iUnion₂.mpr ⟨m, le_rfl, hω⟩))
  have hWm_prob_real : Tendsto (fun m : ℕ =>
      P'.real {ω | δu ≤ |realCycleProductPartial lam δ Z m ω - W ω|}) atTop (𝓝 0) := by
    simpa [Function.comp_def, Measure.real] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hWm_prob
  obtain ⟨m, hmk, hSm_close, hWm_close⟩ :=
    ((Filter.eventually_atTop.mpr ⟨k, fun m hm => hm⟩).and
      ((hSm_lim.eventually
        (lt_mem_nhds (sub_lt_self (Real.exp S_inf) (show 0 < δu ^ 2 * η / 2 by positivity)))).and
      (hWm_prob_real.eventually (gt_mem_nhds hη)))).exists
  -- Step 5: Choose finite box `B = natBox m M` so `sum_B w_m^2 p_m > exp S_m - δu^2 * η / 4`
  -- and `sum_B p_m > 1 - η`.
  obtain ⟨M, hM_w, hM_p⟩ :=
    (((tendsto_sum_natBox_cycleWeight_sq_mul_poissonPointProb lam δ m).eventually
      (lt_mem_nhds (sub_lt_self _ (show 0 < δu ^ 2 * η / 4 by positivity)))).and
      ((tendsto_sum_natBox_poissonPointProb hlam0 m).eventually
        (lt_mem_nhds (sub_lt_self _ hη)))).exists
  let B : Finset (Fin m → ℕ) := natBox m M
  let π : (Fin m → ℕ) → (Fin k → ℕ) := fun c i => c ⟨i.1, lt_of_lt_of_le i.2 hmk⟩
  -- Term A: compare `∫ g(W, Z^{(k)})` with the finite sum `∑_{c ∈ B} g(w_m c, π c) p_m c`.
  let U' : Ω' → ℝ := fun ω =>
    if (fun i : Fin m => Z (i.1 + 1) ω) ∈ B then
      cycleWeight lam δ m (fun i : Fin m => Z (i.1 + 1) ω) else 0
  have hZm_meas : Measurable (fun ω (i : Fin m) => Z (i.1 + 1) ω) :=
    Measurable.of_eval fun (i : Fin m) => hZ_meas (i.1 + 1) (Nat.succ_le_succ (Nat.zero_le _))
  have hZk_meas : Measurable (fun ω (i : Fin k) => Z (i.1 + 1) ω) :=
    Measurable.of_eval fun (i : Fin k) => hZ_meas (i.1 + 1) (Nat.succ_le_succ (Nat.zero_le _))
  have hU'_meas : Measurable U' :=
    (measurable_of_countable (fun c : Fin m → ℕ =>
      if c ∈ B then cycleWeight lam δ m c else 0)).comp hZm_meas
  have hInt_WZ : Integrable (fun ω => g (W ω, fun i : Fin k => Z (i.1 + 1) ω)) P' :=
    Integrable.of_bound
      (g.continuous.measurable.comp (hW_meas.prodMk hZk_meas)).aestronglyMeasurable Mg
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hg_le _)
  have hInt_U'Z : Integrable (fun ω => g (U' ω, fun i : Fin k => Z (i.1 + 1) ω)) P' :=
    Integrable.of_bound
      (g.continuous.measurable.comp (hU'_meas.prodMk hZk_meas)).aestronglyMeasurable Mg
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hg_le _)
  have hZ_B_out : P'.real {ω | (fun i : Fin m => Z (i.1 + 1) ω) ∉ B} < η := by
    rw [measureReal_prefix_notMem_finset hZ_meas B]
    have hsum_B : ∑ c ∈ B, P'.real {ω | ∀ i : Fin m, Z (i.1 + 1) ω = c i} =
        ∑ c ∈ B, poissonPointProb lam m c :=
      Finset.sum_congr rfl fun c _ =>
        measureReal_prefix_eq_poissonPointProb hlam0 hZ_meas hZ_indep hZ_law m c
    rw [hsum_B]; linarith
  have hZ_K0_out : P'.real {ω | (fun i : Fin k => Z (i.1 + 1) ω) ∉ K₀} < η := by
    rw [measureReal_prefix_notMem_finset hZ_meas K₀]
    have hsum_K0 : ∑ c ∈ K₀, P'.real {ω | ∀ i : Fin k, Z (i.1 + 1) ω = c i} =
        ∑ c ∈ K₀, poissonPointProb lam k c :=
      Finset.sum_congr rfl fun c _ =>
        measureReal_prefix_eq_poissonPointProb hlam0 hZ_meas hZ_indep hZ_law k c
    rw [hsum_K0]; linarith
  have hTermA1 : |∫ ω, g (W ω, fun i : Fin k => Z (i.1 + 1) ω) ∂P' -
      ∫ ω, g (U' ω, fun i : Fin k => Z (i.1 + 1) ω) ∂P'| ≤ ε / 10 + 8 * Mg * η := by
    let b1 : Set Ω' := {ω | (fun i : Fin k => Z (i.1 + 1) ω) ∉ K₀}
    let b2 : Set Ω' := {ω | R / 2 < |W ω|}
    let b3 : Set Ω' := {ω | δu ≤ |realCycleProductPartial lam δ Z m ω - W ω|}
    let b4 : Set Ω' := {ω | (fun i : Fin m => Z (i.1 + 1) ω) ∉ B}
    let bad : Set Ω' := b1 ∪ b2 ∪ b3 ∪ b4
    have hbm : MeasurableSet bad :=
      (((hZk_meas K₀.finite_toSet.measurableSet).compl.union
        (measurableSet_lt measurable_const hW_meas.norm)).union
        (measurableSet_le measurable_const
          (((Finset.measurable_prod (Finset.range m) fun j _ =>
            ((measurable_of_countable (fun n : ℕ => (1 + δ (j + 1)) ^ n)).comp
              (hZ_meas (j + 1) (Nat.succ_le_succ (Nat.zero_le j)))).mul
                measurable_const).sub hW_meas).norm))).union
        (hZm_meas B.finite_toSet.measurableSet).compl
    have hbad_le : P'.real bad ≤ 4 * η := by
      have h12 : P'.real (b1 ∪ b2) ≤ P'.real b1 + P'.real b2 := measureReal_union_le _ _
      have h123 : P'.real (b1 ∪ b2 ∪ b3) ≤ P'.real (b1 ∪ b2) + P'.real b3 :=
        measureReal_union_le _ _
      have h1234 : P'.real bad ≤ P'.real (b1 ∪ b2 ∪ b3) + P'.real b4 :=
        measureReal_union_le _ _
      have h3 : P'.real b3 < η := hWm_close
      linarith [hZ_K0_out, hW_R, h3, hZ_B_out]
    have hgood : ∀ ω, ω ∉ bad →
        |g (W ω, fun i : Fin k => Z (i.1 + 1) ω) -
          g (U' ω, fun i : Fin k => Z (i.1 + 1) ω)| ≤ ε / 10 := fun ω hω => by
      have h1 : (fun i : Fin k => Z (i.1 + 1) ω) ∈ K₀ := by
        by_contra hc; exact hω (Or.inl (Or.inl (Or.inl hc)))
      have h2 : |W ω| ≤ R / 2 := not_lt.mp fun hc => hω (Or.inl (Or.inl (Or.inr hc)))
      have h3 : |realCycleProductPartial lam δ Z m ω - W ω| < δu :=
        not_le.mp fun hc => hω (Or.inl (Or.inr hc))
      have h4 : (fun i : Fin m => Z (i.1 + 1) ω) ∈ B := by
        by_contra hc; exact hω (Or.inr hc)
      have hU'_eq : U' ω = realCycleProductPartial lam δ Z m ω := by
        simp only [U', h4, ↓reduceIte, realCycleProductPartial_eq_cycleWeight]
      rw [← hU'_eq, abs_sub_comm] at h3
      have hW_in : W ω ∈ Set.Icc (-R) R := abs_le.mp (h2.trans (by linarith))
      have hU_in : U' ω ∈ Set.Icc (-R) R := abs_le.mp (by
        have htri : |U' ω| ≤ |W ω| + |W ω - U' ω| := by
          simpa [sub_sub_cancel] using abs_sub (W ω) (W ω - U' ω)
        linarith)
      exact (huc _ h1 _ hW_in _ hU_in h3).le
    have hall : ∀ ω, |g (W ω, fun i : Fin k => Z (i.1 + 1) ω) -
        g (U' ω, fun i : Fin k => Z (i.1 + 1) ω)| ≤ 2 * Mg := fun ω => by
      have h1 := hg_le (W ω, fun i : Fin k => Z (i.1 + 1) ω)
      have h2 := hg_le (U' ω, fun i : Fin k => Z (i.1 + 1) ω)
      exact (abs_sub _ _).trans (by linarith)
    have hle := abs_integral_sub_le_of_bad_event (by positivity) hInt_WZ hInt_U'Z hbm hgood hall
    nlinarith
  have hTermA2 : |∫ ω, g (U' ω, fun i : Fin k => Z (i.1 + 1) ω) ∂P' -
      ∑ c ∈ B, g (cycleWeight lam δ m c, π c) * poissonPointProb lam m c| ≤ Mg * η := by
    let S_B : Set Ω' := {ω | (fun i : Fin m => Z (i.1 + 1) ω) ∈ B}
    have hSB_meas : MeasurableSet S_B := hZm_meas B.finite_toSet.measurableSet
    have hU'sum : ∫ ω in S_B, g (U' ω, fun i : Fin k => Z (i.1 + 1) ω) ∂P' =
        ∑ c ∈ B, g (cycleWeight lam δ m c, π c) * poissonPointProb lam m c := by
      rw [setIntegral_prefix_mem_finset hZ_meas B hInt_U'Z
        (v := fun c => g (cycleWeight lam δ m c, π c)) (fun c hc ω hω => by
          have hce : (fun i : Fin m => Z (i.1 + 1) ω) = c := funext hω
          have hke : (fun i : Fin k => Z (i.1 + 1) ω) = π c := funext fun i => by
            simpa [π] using hω ⟨i.1, lt_of_lt_of_le i.2 hmk⟩
          simp only [U', hce, hc, ↓reduceIte, hke])]
      exact Finset.sum_congr rfl fun c _ => by
        rw [measureReal_prefix_eq_poissonPointProb hlam0 hZ_meas hZ_indep hZ_law m c]
    rw [← hU'sum, ← integral_add_compl hSB_meas hInt_U'Z, add_sub_cancel_left]
    calc |∫ ω in S_Bᶜ, g (U' ω, fun i : Fin k => Z (i.1 + 1) ω) ∂P'|
        = ‖∫ ω in S_Bᶜ, g (U' ω, fun i : Fin k => Z (i.1 + 1) ω) ∂P'‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ ω in S_Bᶜ, ‖g (U' ω, fun i : Fin k => Z (i.1 + 1) ω)‖ ∂P' :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ in S_Bᶜ, Mg ∂P' :=
          setIntegral_mono_on hInt_U'Z.norm.integrableOn
            (integrableOn_const (hs := measure_ne_top P' _))
            hSB_meas.compl fun ω _ => by simpa [Real.norm_eq_abs] using hg_le _
      _ = Mg * P'.real S_Bᶜ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ Mg * η := mul_le_mul_of_nonneg_left hZ_B_out.le hMg.le
  -- Term B & C: eventually in `n`, compare `∫ g(F_n, X_n^{(k)})` with the finite sum.
  let U : ∀ n, Ω n → ℝ := fun n ω =>
    if (fun i : Fin m => X n (i.1 + 1) ω) ∈ B then
      cycleWeight lam δ m (fun i : Fin m => X n (i.1 + 1) ω) else 0
  have hL2_ev := eventually_integral_sub_cutoff_sq_le hF_nn hX_meas hB1 hB2 hB4 m B
    (show 0 < δu ^ 2 * η / 4 by positivity)
  have hBsum_lim : Tendsto (fun n => ∑ c ∈ B, g (cycleWeight lam δ m c, π c) *
      (μ n).real {ω | ∀ i : Fin m, X n (i.1 + 1) ω = c i}) atTop
      (𝓝 (∑ c ∈ B, g (cycleWeight lam δ m c, π c) * poissonPointProb lam m c)) :=
    tendsto_finsetSum B fun c _ => (hB1 m c).const_mul _
  have hBmass_lim : Tendsto (fun n => ∑ c ∈ B,
      (μ n).real {ω | ∀ i : Fin m, X n (i.1 + 1) ω = c i}) atTop
      (𝓝 (∑ c ∈ B, poissonPointProb lam m c)) :=
    tendsto_finsetSum B fun c _ => hB1 m c
  have hK0mass_lim : Tendsto (fun n => ∑ c ∈ K₀,
      (μ n).real {ω | ∀ i : Fin k, X n (i.1 + 1) ω = c i}) atTop
      (𝓝 (∑ c ∈ K₀, poissonPointProb lam k c)) :=
    tendsto_finsetSum K₀ fun c _ => hB1 k c
  filter_upwards [hF_meas, hX_meas, hB4.1, hB4.2 1 one_pos, hL2_ev,
    Metric.tendsto_nhds.mp hBsum_lim (ε / 10) (by positivity),
    hBmass_lim.eventually (lt_mem_nhds hM_p),
    hK0mass_lim.eventually (lt_mem_nhds hM₀)] with
    n hFm hXm hF2i hF2_le hL2_le hBsum_close hBmass_gt hK0mass_gt
  have hXm_meas : Measurable (fun ω (i : Fin m) => X n (i.1 + 1) ω) :=
    Measurable.of_eval fun (i : Fin m) => hXm (i.1 + 1) (Nat.succ_le_succ (Nat.zero_le _))
  have hXk_meas : Measurable (fun ω (i : Fin k) => X n (i.1 + 1) ω) :=
    Measurable.of_eval fun (i : Fin k) => hXm (i.1 + 1) (Nat.succ_le_succ (Nat.zero_le _))
  have hUn_meas : Measurable (U n) :=
    (measurable_of_countable (fun c : Fin m → ℕ =>
      if c ∈ B then cycleWeight lam δ m c else 0)).comp hXm_meas
  have hInt_FX : Integrable (fun ω => g (F n ω, fun i : Fin k => X n (i.1 + 1) ω)) (μ n) :=
    Integrable.of_bound
      (g.continuous.measurable.comp (hFm.prodMk hXk_meas)).aestronglyMeasurable Mg
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hg_le _)
  have hInt_UX : Integrable (fun ω => g (U n ω, fun i : Fin k => X n (i.1 + 1) ω)) (μ n) :=
    Integrable.of_bound
      (g.continuous.measurable.comp (hUn_meas.prodMk hXk_meas)).aestronglyMeasurable Mg
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hg_le _)
  have hX_B_out : (μ n).real {ω | (fun i : Fin m => X n (i.1 + 1) ω) ∉ B} < η := by
    rw [measureReal_prefix_notMem_finset hXm B]; linarith
  have hX_K0_out : (μ n).real {ω | (fun i : Fin k => X n (i.1 + 1) ω) ∉ K₀} < η := by
    rw [measureReal_prefix_notMem_finset hXm K₀]; linarith
  have hF_R_out : (μ n).real {ω | R / 2 < |F n ω|} < η := by
    have hm : MeasurableSet {ω | R / 2 < |F n ω|} :=
      measurableSet_lt measurable_const hFm.norm
    have hmk : (R / 2) ^ 2 * (μ n).real {ω | R / 2 < |F n ω|} ≤ ∫ ω, (F n ω) ^ 2 ∂μ n := by
      calc (R / 2) ^ 2 * (μ n).real {ω | R / 2 < |F n ω|}
          = ∫ _ in {ω | R / 2 < |F n ω|}, (R / 2) ^ 2 ∂μ n := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ ω in {ω | R / 2 < |F n ω|}, (F n ω) ^ 2 ∂μ n :=
            setIntegral_mono_on (integrableOn_const (hs := measure_ne_top (μ n) _))
              hF2i.integrableOn hm fun ω hω => by
                have := pow_le_pow_left₀ (half_pos hR_pos).le (le_of_lt hω) 2
                simpa [sq_abs] using this
        _ ≤ ∫ ω, (F n ω) ^ 2 ∂μ n :=
            setIntegral_le_integral hF2i (ae_of_all _ fun _ => sq_nonneg _)
    have hdiv : (μ n).real {ω | R / 2 < |F n ω|} ≤ (Real.exp S_inf + 1) / (R / 2) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos (half_pos hR_pos)), mul_comm]
      exact hmk.trans hF2_le
    exact hdiv.trans_lt hF_R_const
  have hFU_out : (μ n).real {ω | δu ≤ |F n ω - U n ω|} < η := by
    have hm : MeasurableSet {ω | δu ≤ |F n ω - U n ω|} :=
      measurableSet_le measurable_const (hFm.sub hUn_meas).norm
    have hdiff_i : Integrable (fun ω => (F n ω - U n ω) ^ 2) (μ n) := by
      have hU_bdd : ∀ ω, |U n ω| ≤ ∑ c ∈ B, |cycleWeight lam δ m c| := fun ω => by
        by_cases hc : (fun i : Fin m => X n (i.1 + 1) ω) ∈ B
        · simp only [U, hc, ↓reduceIte]
          exact Finset.single_le_sum (f := fun c => |cycleWeight lam δ m c|)
            (fun _ _ => abs_nonneg _) hc
        · simp only [U, hc, ↓reduceIte, abs_zero]
          exact Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hU_mem : MemLp (U n) 2 (μ n) :=
        MemLp.of_bound hUn_meas.aestronglyMeasurable (∑ c ∈ B, |cycleWeight lam δ m c|)
          (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hU_bdd ω)
      have hF_mem : MemLp (F n) 2 (μ n) := by
        rw [memLp_two_iff_integrable_sq hFm.aestronglyMeasurable]; exact hF2i
      exact (memLp_two_iff_integrable_sq (hFm.sub hUn_meas).aestronglyMeasurable).mp
        (hF_mem.sub hU_mem)
    have hmk : δu ^ 2 * (μ n).real {ω | δu ≤ |F n ω - U n ω|} ≤
        ∫ ω, (F n ω - U n ω) ^ 2 ∂μ n := by
      calc δu ^ 2 * (μ n).real {ω | δu ≤ |F n ω - U n ω|}
          = ∫ _ in {ω | δu ≤ |F n ω - U n ω|}, δu ^ 2 ∂μ n := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ ω in {ω | δu ≤ |F n ω - U n ω|}, (F n ω - U n ω) ^ 2 ∂μ n :=
            setIntegral_mono_on (integrableOn_const (hs := measure_ne_top (μ n) _))
              hdiff_i.integrableOn hm fun ω hω => by
                have := pow_le_pow_left₀ hδu_pos.le hω 2
                simpa [sq_abs] using this
        _ ≤ ∫ ω, (F n ω - U n ω) ^ 2 ∂μ n :=
            setIntegral_le_integral hdiff_i (ae_of_all _ fun _ => sq_nonneg _)
    have hlt_sq : ∫ ω, (F n ω - U n ω) ^ 2 ∂μ n < δu ^ 2 * η := by
      have : Real.exp S_inf - ∑ c ∈ B, cycleWeight lam δ m c ^ 2 * poissonPointProb lam m c +
          δu ^ 2 * η / 4 < δu ^ 2 * η := by linarith
      exact hL2_le.trans_lt this
    have : δu ^ 2 * (μ n).real {ω | δu ≤ |F n ω - U n ω|} < δu ^ 2 * η := hmk.trans_lt hlt_sq
    exact lt_of_mul_lt_mul_left this (sq_nonneg δu)
  have hTermC : |∫ ω, g (F n ω, fun i : Fin k => X n (i.1 + 1) ω) ∂μ n -
      ∫ ω, g (U n ω, fun i : Fin k => X n (i.1 + 1) ω) ∂μ n| ≤ ε / 10 + 6 * Mg * η := by
    let b1 : Set (Ω n) := {ω | (fun i : Fin k => X n (i.1 + 1) ω) ∉ K₀}
    let b2 : Set (Ω n) := {ω | R / 2 < |F n ω|}
    let b3 : Set (Ω n) := {ω | δu ≤ |F n ω - U n ω|}
    let bad : Set (Ω n) := b1 ∪ b2 ∪ b3
    have hbm : MeasurableSet bad :=
      ((hXk_meas K₀.finite_toSet.measurableSet).compl.union
        (measurableSet_lt measurable_const hFm.norm)).union
        (measurableSet_le measurable_const (hFm.sub hUn_meas).norm)
    have hbad_le : (μ n).real bad ≤ 3 * η := by
      have h12 : (μ n).real (b1 ∪ b2) ≤ (μ n).real b1 + (μ n).real b2 :=
        measureReal_union_le _ _
      have h123 : (μ n).real bad ≤ (μ n).real (b1 ∪ b2) + (μ n).real b3 :=
        measureReal_union_le _ _
      linarith [hX_K0_out, hF_R_out, hFU_out]
    have hgood : ∀ ω, ω ∉ bad →
        |g (F n ω, fun i : Fin k => X n (i.1 + 1) ω) -
          g (U n ω, fun i : Fin k => X n (i.1 + 1) ω)| ≤ ε / 10 := fun ω hω => by
      have h1 : (fun i : Fin k => X n (i.1 + 1) ω) ∈ K₀ := by
        by_contra hc; exact hω (Or.inl (Or.inl hc))
      have h2 : |F n ω| ≤ R / 2 := not_lt.mp fun hc => hω (Or.inl (Or.inr hc))
      have h3 : |F n ω - U n ω| < δu := not_le.mp fun hc => hω (Or.inr hc)
      have hF_in : F n ω ∈ Set.Icc (-R) R := abs_le.mp (h2.trans (by linarith))
      have hU_in : U n ω ∈ Set.Icc (-R) R := abs_le.mp (by
        have htri : |U n ω| ≤ |F n ω| + |F n ω - U n ω| := by
          simpa [sub_sub_cancel] using abs_sub (F n ω) (F n ω - U n ω)
        linarith)
      exact (huc _ h1 _ hF_in _ hU_in h3).le
    have hall : ∀ ω, |g (F n ω, fun i : Fin k => X n (i.1 + 1) ω) -
        g (U n ω, fun i : Fin k => X n (i.1 + 1) ω)| ≤ 2 * Mg := fun ω => by
      have h1 := hg_le (F n ω, fun i : Fin k => X n (i.1 + 1) ω)
      have h2 := hg_le (U n ω, fun i : Fin k => X n (i.1 + 1) ω)
      exact (abs_sub _ _).trans (by linarith)
    have hle := abs_integral_sub_le_of_bad_event (by positivity) hInt_FX hInt_UX hbm hgood hall
    nlinarith
  have hTermB : |∫ ω, g (U n ω, fun i : Fin k => X n (i.1 + 1) ω) ∂μ n -
      ∑ c ∈ B, g (cycleWeight lam δ m c, π c) *
        (μ n).real {ω | ∀ i : Fin m, X n (i.1 + 1) ω = c i}| ≤ Mg * η := by
    let S_B : Set (Ω n) := {ω | (fun i : Fin m => X n (i.1 + 1) ω) ∈ B}
    have hSB_meas : MeasurableSet S_B := hXm_meas B.finite_toSet.measurableSet
    have hUsum : ∫ ω in S_B, g (U n ω, fun i : Fin k => X n (i.1 + 1) ω) ∂μ n =
        ∑ c ∈ B, g (cycleWeight lam δ m c, π c) *
          (μ n).real {ω | ∀ i : Fin m, X n (i.1 + 1) ω = c i} :=
      setIntegral_prefix_mem_finset hXm B hInt_UX
        (v := fun c => g (cycleWeight lam δ m c, π c)) (fun c hc ω hω => by
          have hce : (fun i : Fin m => X n (i.1 + 1) ω) = c := funext hω
          have hke : (fun i : Fin k => X n (i.1 + 1) ω) = π c := funext fun i => by
            simpa [π] using hω ⟨i.1, lt_of_lt_of_le i.2 hmk⟩
          simp only [U, hce, hc, ↓reduceIte, hke])
    rw [← hUsum, ← integral_add_compl hSB_meas hInt_UX, add_sub_cancel_left]
    calc |∫ ω in S_Bᶜ, g (U n ω, fun i : Fin k => X n (i.1 + 1) ω) ∂μ n|
        = ‖∫ ω in S_Bᶜ, g (U n ω, fun i : Fin k => X n (i.1 + 1) ω) ∂μ n‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ ω in S_Bᶜ, ‖g (U n ω, fun i : Fin k => X n (i.1 + 1) ω)‖ ∂μ n :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ in S_Bᶜ, Mg ∂μ n :=
          setIntegral_mono_on hInt_UX.norm.integrableOn
            (integrableOn_const (hs := measure_ne_top (μ n) _))
            hSB_meas.compl fun ω _ => by simpa [Real.norm_eq_abs] using hg_le _
      _ = Mg * (μ n).real S_Bᶜ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ Mg * η := mul_le_mul_of_nonneg_left hX_B_out.le hMg.le
  rw [Real.dist_eq] at hBsum_close ⊢
  have h16 : 16 * Mg * η = 2 * ε / 3 := by simp only [η]; field_simp [hMg.ne']; ring
  have hA1' : |∫ ω, g (U' ω, fun i : Fin k => Z (i.1 + 1) ω) ∂P' -
      ∫ ω, g (W ω, fun i : Fin k => Z (i.1 + 1) ω) ∂P'| ≤ ε / 10 + 8 * Mg * η := by
    rw [abs_sub_comm]; exact hTermA1
  have hA2' : |∑ c ∈ B, g (cycleWeight lam δ m c, π c) * poissonPointProb lam m c -
      ∫ ω, g (U' ω, fun i : Fin k => Z (i.1 + 1) ω) ∂P'| ≤ Mg * η := by
    rw [abs_sub_comm]; exact hTermA2
  have htri : |∫ ω, g (F n ω, fun i : Fin k => X n (i.1 + 1) ω) ∂μ n -
      ∫ ω, g (W ω, fun i : Fin k => Z (i.1 + 1) ω) ∂P'| ≤
      |∫ ω, g (F n ω, fun i : Fin k => X n (i.1 + 1) ω) ∂μ n -
        ∫ ω, g (U n ω, fun i : Fin k => X n (i.1 + 1) ω) ∂μ n| +
      |∫ ω, g (U n ω, fun i : Fin k => X n (i.1 + 1) ω) ∂μ n -
        ∑ c ∈ B, g (cycleWeight lam δ m c, π c) *
          (μ n).real {ω | ∀ i : Fin m, X n (i.1 + 1) ω = c i}| +
      |∑ c ∈ B, g (cycleWeight lam δ m c, π c) *
          (μ n).real {ω | ∀ i : Fin m, X n (i.1 + 1) ω = c i} -
        ∑ c ∈ B, g (cycleWeight lam δ m c, π c) * poissonPointProb lam m c| +
      |∑ c ∈ B, g (cycleWeight lam δ m c, π c) * poissonPointProb lam m c -
        ∫ ω, g (U' ω, fun i : Fin k => Z (i.1 + 1) ω) ∂P'| +
      |∫ ω, g (U' ω, fun i : Fin k => Z (i.1 + 1) ω) ∂P' -
        ∫ ω, g (W ω, fun i : Fin k => Z (i.1 + 1) ω) ∂P'| := by
    have := abs_sub_le (∫ ω, g (F n ω, fun i : Fin k => X n (i.1 + 1) ω) ∂μ n)
      (∫ ω, g (U n ω, fun i : Fin k => X n (i.1 + 1) ω) ∂μ n)
      (∫ ω, g (W ω, fun i : Fin k => Z (i.1 + 1) ω) ∂P')
    have := abs_sub_le (∫ ω, g (U n ω, fun i : Fin k => X n (i.1 + 1) ω) ∂μ n)
      (∑ c ∈ B, g (cycleWeight lam δ m c, π c) *
        (μ n).real {ω | ∀ i : Fin m, X n (i.1 + 1) ω = c i})
      (∫ ω, g (W ω, fun i : Fin k => Z (i.1 + 1) ω) ∂P')
    have := abs_sub_le (∑ c ∈ B, g (cycleWeight lam δ m c, π c) *
        (μ n).real {ω | ∀ i : Fin m, X n (i.1 + 1) ω = c i})
      (∑ c ∈ B, g (cycleWeight lam δ m c, π c) * poissonPointProb lam m c)
      (∫ ω, g (W ω, fun i : Fin k => Z (i.1 + 1) ω) ∂P')
    have := abs_sub_le (∑ c ∈ B, g (cycleWeight lam δ m c, π c) * poissonPointProb lam m c)
      (∫ ω, g (U' ω, fun i : Fin k => Z (i.1 + 1) ω) ∂P')
      (∫ ω, g (W ω, fun i : Fin k => Z (i.1 + 1) ω) ∂P')
    linarith
  linarith [htri, hTermC, hTermB, hBsum_close, hA2', hA1', h16]

/-- **Lower-tail corollary of Janson's small subgraph conditioning.**
If `1 + δ ℓ ≠ 0` for all `ℓ ≥ 3`, then conditional on `X_{1,n} = X_{2,n} = 0`, `F_n` is bounded
away from `0` in probability: for every deterministic sequence `ε_n → 0`,
`P(F_n < ε_n | X_{1,n} = X_{2,n} = 0) → 0`, and in particular
`P(F_n > 0 | X_{1,n} = X_{2,n} = 0) → 1`. -/
theorem janson_ssc_lower_tail_given_simple {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {F : ∀ n, Ω n → ℝ} {X : ∀ n, ℕ → Ω n → ℕ} {lam δ : ℕ → ℝ}
    (hlam : ∀ ℓ ≥ 1, 0 < lam ℓ)
    (hF_meas : ∀ᶠ n in atTop, Measurable (F n))
    (hF_nn : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ n, 0 ≤ F n ω)
    (hX_meas : ∀ᶠ n in atTop, ∀ ℓ ≥ 1, Measurable (X n ℓ))
    (hB1 : ∀ (m : ℕ) (c : Fin m → ℕ),
      Tendsto (fun n => (μ n).real {ω | ∀ i : Fin m, X n (i.1 + 1) ω = c i})
        atTop (𝓝 (poissonPointProb lam m c)))
    (hB2 : ∀ (m : ℕ) (j : Fin m → ℕ),
      (∀ᶠ n in atTop, Integrable (fun ω =>
        F n ω * ∏ i : Fin m, ((X n (i.1 + 1) ω).descFactorial (j i) : ℝ)) (μ n)) ∧
      Tendsto (fun n => ∫ ω,
        F n ω * ∏ i : Fin m, ((X n (i.1 + 1) ω).descFactorial (j i) : ℝ) ∂μ n)
        atTop (𝓝 (∏ i : Fin m, (lam (i.1 + 1) * (1 + δ (i.1 + 1))) ^ j i)))
    (hsum : Summable (fun k : ℕ => lam (k + 1) * δ (k + 1) ^ 2))
    (hB4 : (∀ᶠ n in atTop, Integrable (fun ω => (F n ω) ^ 2) (μ n)) ∧
      ∀ ε > 0, ∀ᶠ n in atTop,
        ∫ ω, (F n ω) ^ 2 ∂μ n ≤ Real.exp (∑' k : ℕ, lam (k + 1) * δ (k + 1) ^ 2) + ε)
    (hnz : ∀ ℓ ≥ 3, 1 + δ ℓ ≠ 0) :
    (∀ (eps : ℕ → ℝ), Tendsto eps atTop (𝓝 0) →
      Tendsto (fun n =>
        (μ n).real {ω | F n ω < eps n ∧ X n 1 ω = 0 ∧ X n 2 ω = 0} /
          (μ n).real {ω | X n 1 ω = 0 ∧ X n 2 ω = 0}) atTop (𝓝 0)) ∧
    Tendsto (fun n =>
      (μ n).real {ω | 0 < F n ω ∧ X n 1 ω = 0 ∧ X n 2 ω = 0} /
        (μ n).real {ω | X n 1 ω = 0 ∧ X n 2 ω = 0}) atTop (𝓝 1) := by
  let P0 := poissonProductMeasure lam
  let Z0 : ℕ → (ℕ → ℕ) → ℕ := fun ℓ z => z (ℓ - 1)
  have hZ0_meas : ∀ ℓ ≥ 1, Measurable (Z0 ℓ) := fun ℓ _ => measurable_pi_apply (ℓ - 1)
  have hZ0_indep : iIndepFun (fun k => Z0 (k + 1)) P0 := iIndepFun_poissonProductMeasure lam
  have hZ0_law : ∀ ℓ ≥ 1, HasLaw (Z0 ℓ) (poissonMeasure (Real.toNNReal (lam ℓ))) P0 :=
    fun ℓ hℓ => by
      have h1 : ℓ - 1 + 1 = ℓ := Nat.sub_add_cancel hℓ
      simpa [Z0, h1] using hasLaw_eval_poissonProductMeasure lam (ℓ - 1)
  have hδ_ge : ∀ ℓ ≥ 1, 0 ≤ 1 + δ ℓ := fun ℓ hℓ => one_add_delta_nonneg_of_B2 hlam hF_nn hB2 hℓ
  obtain ⟨W, hW_meas, hW_lim, _, hW_pos⟩ := real_cycle_product_well_defined_and_pos lam δ
    (fun ℓ hℓ => (hlam ℓ hℓ).le) hδ_ge hsum Z0 hZ0_meas hZ0_indep hZ0_law
  have hsimp_eq : ∀ n, {ω | X n 1 ω = 0 ∧ X n 2 ω = 0} =
      {ω | ∀ i : Fin 2, X n (i.1 + 1) ω = (0 : Fin 2 → ℕ) i} := fun n => by
    ext ω; simp [Fin.forall_fin_two]
  have hsimp_lim : Tendsto (fun n => (μ n).real {ω | X n 1 ω = 0 ∧ X n 2 ω = 0}) atTop
      (𝓝 (poissonPointProb lam 2 0)) := by
    simpa only [hsimp_eq] using hB1 2 0
  have hp2_pos : 0 < poissonPointProb lam 2 0 := poissonPointProb_pos hlam 2 0
  have hP0_simp : P0.real {z | Z0 1 z = 0 ∧ Z0 2 z = 0} = poissonPointProb lam 2 0 := by
    have hset : {z | Z0 1 z = 0 ∧ Z0 2 z = 0} =
        {z | ∀ i : Fin 2, Z0 (i.1 + 1) z = (0 : Fin 2 → ℕ) i} := by
      ext z; simp [Fin.forall_fin_two]
    rw [hset]
    exact measureReal_prefix_eq_poissonPointProb (fun ℓ hℓ => (hlam ℓ hℓ).le)
      hZ0_meas hZ0_indep hZ0_law 2 0
  have hlower_const : ∀ η > 0, ∃ c₀ > 0, ∀ᶠ n in atTop,
      (μ n).real {ω | F n ω < c₀ ∧ X n 1 ω = 0 ∧ X n 2 ω = 0} /
        (μ n).real {ω | X n 1 ω = 0 ∧ X n 2 ω = 0} < η := by
    intro η hη
    let E : ℕ → Set (ℕ → ℕ) := fun r =>
      {z | W z < 2 / ((r : ℝ) + 1) ∧ Z0 1 z = 0 ∧ Z0 2 z = 0}
    have hE_lim : Tendsto (fun r => P0 (E r)) atTop (𝓝 (P0 (⋂ r, E r))) :=
      tendsto_measure_iInter_atTop
        (fun r => ((measurableSet_lt hW_meas measurable_const).inter
          (((hZ0_meas 1 le_rfl) (measurableSet_singleton 0)).inter
            ((hZ0_meas 2 (by omega)) (measurableSet_singleton 0)))).nullMeasurableSet)
        (fun _ _ hr _ hz => ⟨lt_of_lt_of_le hz.1
          (div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hr 1)), hz.2⟩)
        ⟨0, measure_ne_top P0 _⟩
    have hInter_zero : P0 (⋂ r, E r) = 0 := by
      have hsub : (⋂ r, E r) ⊆ {z | ¬ (Z0 1 z = 0 ∧ Z0 2 z = 0 → 0 < W z)} := by
        intro z hz hpos
        have hz0 : Z0 1 z = 0 ∧ Z0 2 z = 0 := (Set.mem_iInter.mp hz 0).2
        have hWz : 0 < W z := hpos hz0
        obtain ⟨r, hr⟩ := exists_nat_gt (2 / W z)
        have hlt := (Set.mem_iInter.mp hz r).1
        have : 2 / ((r : ℝ) + 1) < W z := by
          rw [div_lt_iff₀ (by positivity)]
          rw [div_lt_iff₀ hWz] at hr; nlinarith
        linarith
      exact measure_mono_null hsub (ae_iff.mp (hW_pos hnz))
    rw [hInter_zero] at hE_lim
    have hE_lim_real : Tendsto (fun r => P0.real (E r)) atTop (𝓝 0) := by
      simpa [Function.comp_def, Measure.real] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hE_lim
    obtain ⟨r, hr⟩ := (hE_lim_real.eventually
      (gt_mem_nhds (show 0 < η * poissonPointProb lam 2 0 / 3 by positivity))).exists
    let c₀ : ℝ := 1 / ((r : ℝ) + 1); have hc₀ : 0 < c₀ := by positivity
    let φ : ℝ → ℝ := fun x => max 0 (min 1 ((x - c₀) / c₀))
    have hφ_cont : Continuous φ :=
      continuous_const.max
        (continuous_const.min ((continuous_id.sub continuous_const).div_const c₀))
    let g_raw : ℝ × (Fin 2 → ℕ) → ℝ := fun p => if p.2 = 0 then φ p.1 else 0
    have hg_cont : Continuous g_raw := by
      have hmul : Continuous fun p : ℝ × (Fin 2 → ℕ) =>
          φ p.1 * (if p.2 = 0 then (1 : ℝ) else 0) :=
        (hφ_cont.comp continuous_fst).mul
          ((continuous_of_discreteTopology (f := fun c : Fin 2 → ℕ =>
            if c = 0 then (1 : ℝ) else 0)).comp continuous_snd)
      exact hmul.congr fun p => by dsimp only [g_raw]; split_ifs <;> simp
    have hg_range : ∀ p, 0 ≤ g_raw p ∧ g_raw p ≤ 1 := fun p => by
      dsimp only [g_raw, φ]; split_ifs
      · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      · exact ⟨le_rfl, zero_le_one⟩
    let g : (ℝ × (Fin 2 → ℕ)) →ᵇ ℝ :=
      BoundedContinuousFunction.mkOfBound ⟨g_raw, hg_cont⟩ 1 fun p q => by
        dsimp only [ContinuousMap.coe_mk]
        rw [Real.dist_eq, abs_le]
        have hp := hg_range p; have hq := hg_range q
        constructor <;> linarith
    have hg_lim := janson_small_subgraph_conditioning hlam hF_meas hF_nn hX_meas hB1 hB2 hsum hB4
      hZ0_meas hZ0_indep hZ0_law hW_meas hW_lim 2 g
    have hg_P0_ge : poissonPointProb lam 2 0 - P0.real (E r) ≤
        ∫ z, g (W z, fun i : Fin 2 => Z0 (i.1 + 1) z) ∂P0 := by
      let G : Set (ℕ → ℕ) := {z | 2 * c₀ ≤ W z ∧ Z0 1 z = 0 ∧ Z0 2 z = 0}
      have hG_meas : MeasurableSet G :=
        (measurableSet_le measurable_const hW_meas).inter
          (((hZ0_meas 1 le_rfl) (measurableSet_singleton 0)).inter
            ((hZ0_meas 2 (by omega)) (measurableSet_singleton 0)))
      have hInt_g : Integrable (fun z => g (W z, fun i : Fin 2 => Z0 (i.1 + 1) z)) P0 :=
        Integrable.of_bound (g.continuous.measurable.comp (hW_meas.prodMk
          (Measurable.of_eval fun i : Fin 2 => hZ0_meas (i.1 + 1)
            (Nat.succ_le_succ (Nat.zero_le _))))).aestronglyMeasurable ‖g‖
          (ae_of_all _ fun z => g.norm_coe_le_norm _)
      have hG_le : P0.real G ≤ ∫ z, g (W z, fun i : Fin 2 => Z0 (i.1 + 1) z) ∂P0 := by
        calc P0.real G = ∫ _ in G, (1 : ℝ) ∂P0 := by
              rw [setIntegral_const, smul_eq_mul, mul_one]
          _ ≤ ∫ z in G, g (W z, fun i : Fin 2 => Z0 (i.1 + 1) z) ∂P0 :=
              setIntegral_mono_on (integrableOn_const (hs := measure_ne_top P0 _))
                hInt_g.integrableOn hG_meas fun z hz => by
                  have h0 : (fun i : Fin 2 => Z0 (i.1 + 1) z) = 0 :=
                    funext fun i => by
                      fin_cases i
                      · exact hz.2.1
                      · exact hz.2.2
                  change (1 : ℝ) ≤ g_raw (W z, fun i : Fin 2 => Z0 (i.1 + 1) z)
                  simp only [g_raw, h0, ↓reduceIte, φ]
                  have hge1 : 1 ≤ (W z - c₀) / c₀ := by
                    rw [le_div_iff₀ hc₀]; linarith [hz.1]
                  rw [min_eq_left hge1, max_eq_right zero_le_one]
          _ ≤ ∫ z, g (W z, fun i : Fin 2 => Z0 (i.1 + 1) z) ∂P0 :=
              setIntegral_le_integral hInt_g (ae_of_all _ fun z => (hg_range _).1)
      have hpart : P0.real {z | Z0 1 z = 0 ∧ Z0 2 z = 0} = P0.real G + P0.real (E r) := by
        have hdisj : Disjoint G (E r) := Set.disjoint_left.mpr fun z h1 h2 => by
          have : 2 * c₀ = 2 / ((r : ℝ) + 1) := by simp [c₀]; ring
          linarith [h1.1, h2.1]
        have hun : G ∪ E r = {z | Z0 1 z = 0 ∧ Z0 2 z = 0} := by
          ext z; simp only [Set.mem_union, G, E, Set.mem_ofPred_eq]
          have h2c : 2 * c₀ = 2 / ((r : ℝ) + 1) := by simp [c₀]; ring
          rw [h2c]; constructor
          · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
          · intro h; rcases le_or_gt (2 / ((r : ℝ) + 1)) (W z) with hle | hlt
            · exact Or.inl ⟨hle, h⟩
            · exact Or.inr ⟨hlt, h⟩
        have hE_meas : MeasurableSet (E r) :=
          (measurableSet_lt hW_meas measurable_const).inter
            (((hZ0_meas 1 le_rfl) (measurableSet_singleton 0)).inter
              ((hZ0_meas 2 (by omega)) (measurableSet_singleton 0)))
        rw [← hun, measureReal_union hdisj hE_meas]
      linarith [hP0_simp, hpart, hG_le]
    have hlim_gt : poissonPointProb lam 2 0 * (1 - η / 2) <
        ∫ z, g (W z, fun i : Fin 2 => Z0 (i.1 + 1) z) ∂P0 := by
      nlinarith [hr, hp2_pos, hη, hg_P0_ge]
    refine ⟨c₀, hc₀, ?_⟩
    have hratio : Tendsto (fun n =>
        (∫ ω, g (F n ω, fun i : Fin 2 => X n (i.1 + 1) ω) ∂μ n) /
          (μ n).real {ω | X n 1 ω = 0 ∧ X n 2 ω = 0}) atTop
        (𝓝 ((∫ z, g (W z, fun i : Fin 2 => Z0 (i.1 + 1) z) ∂P0) /
          poissonPointProb lam 2 0)) := hg_lim.div hsimp_lim hp2_pos.ne'
    have hgt : 1 - η < (∫ z, g (W z, fun i : Fin 2 => Z0 (i.1 + 1) z) ∂P0) /
        poissonPointProb lam 2 0 := by
      rw [lt_div_iff₀ hp2_pos]; nlinarith
    filter_upwards [hF_meas, hX_meas, hsimp_lim.eventually (lt_mem_nhds hp2_pos),
      hratio.eventually (lt_mem_nhds hgt)] with n hFm hXm hsimp_pos hrat_gt
    let S : Set (Ω n) := {ω | X n 1 ω = 0 ∧ X n 2 ω = 0}
    let G : Set (Ω n) := {ω | c₀ ≤ F n ω ∧ X n 1 ω = 0 ∧ X n 2 ω = 0}
    let L : Set (Ω n) := {ω | F n ω < c₀ ∧ X n 1 ω = 0 ∧ X n 2 ω = 0}
    have hG_meas : MeasurableSet G :=
      (measurableSet_le measurable_const hFm).inter
        (((hXm 1 le_rfl) (measurableSet_singleton 0)).inter
          ((hXm 2 (by omega)) (measurableSet_singleton 0)))
    have hL_meas : MeasurableSet L :=
      (measurableSet_lt hFm measurable_const).inter
        (((hXm 1 le_rfl) (measurableSet_singleton 0)).inter
          ((hXm 2 (by omega)) (measurableSet_singleton 0)))
    have hInt_gn : Integrable (fun ω => g (F n ω, fun i : Fin 2 => X n (i.1 + 1) ω)) (μ n) :=
      Integrable.of_bound (g.continuous.measurable.comp (hFm.prodMk
        (Measurable.of_eval fun i : Fin 2 => hXm (i.1 + 1)
          (Nat.succ_le_succ (Nat.zero_le _))))).aestronglyMeasurable ‖g‖
        (ae_of_all _ fun ω => g.norm_coe_le_norm _)
    have hgn_le : ∫ ω, g (F n ω, fun i : Fin 2 => X n (i.1 + 1) ω) ∂μ n ≤ (μ n).real G := by
      calc ∫ ω, g (F n ω, fun i : Fin 2 => X n (i.1 + 1) ω) ∂μ n
          ≤ ∫ ω, G.indicator (fun _ => (1 : ℝ)) ω ∂μ n :=
            integral_mono hInt_gn ((integrable_const _).indicator hG_meas) fun ω => by
              change g_raw (F n ω, fun i : Fin 2 => X n (i.1 + 1) ω) ≤ _
              by_cases hω : ω ∈ G
              · rw [Set.indicator_of_mem hω]; exact (hg_range _).2
              · rw [Set.indicator_of_notMem hω]; dsimp only [g_raw, φ]
                split_ifs with h0
                · have h12 : X n 1 ω = 0 ∧ X n 2 ω = 0 :=
                    ⟨congrFun h0 0, congrFun h0 1⟩
                  have hlt : F n ω < c₀ := lt_of_not_ge fun hge => hω ⟨hge, h12⟩
                  have hneg : (F n ω - c₀) / c₀ ≤ 0 :=
                    div_nonpos_of_nonpos_of_nonneg (by linarith) hc₀.le
                  exact max_le le_rfl ((min_le_right _ _).trans hneg)
                · exact le_rfl
        _ = (μ n).real G := by rw [integral_indicator_const _ hG_meas, smul_eq_mul, mul_one]
    have hpart : (μ n).real S = (μ n).real G + (μ n).real L := by
      have hdisj : Disjoint G L := Set.disjoint_left.mpr fun _ h1 h2 => by linarith [h1.1, h2.1]
      have hun : G ∪ L = S := by
        ext ω; simp only [Set.mem_union, G, L, S, Set.mem_ofPred_eq]
        constructor
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
        · intro h; rcases le_or_gt c₀ (F n ω) with hle | hlt
          · exact Or.inl ⟨hle, h⟩
          · exact Or.inr ⟨hlt, h⟩
      rw [← hun, measureReal_union hdisj hL_meas]
    have hdiv_ge : 1 - η < (μ n).real G / (μ n).real S :=
      lt_of_lt_of_le hrat_gt (div_le_div_of_nonneg_right hgn_le hsimp_pos.le)
    have hsum_div : (μ n).real G / (μ n).real S + (μ n).real L / (μ n).real S = 1 := by
      rw [← add_div, ← hpart, div_self hsimp_pos.ne']
    change (μ n).real L / (μ n).real S < η; linarith
  refine ⟨fun eps heps => Metric.tendsto_nhds.mpr fun η hη => ?_,
    Metric.tendsto_nhds.mpr fun η hη => ?_⟩
  · obtain ⟨c₀, hc₀, hlt⟩ := hlower_const η hη
    filter_upwards [hlt, heps.eventually (gt_mem_nhds hc₀),
      hsimp_lim.eventually (lt_mem_nhds hp2_pos)] with n hn hepsn hsimp_pos
    have hsub : {ω | F n ω < eps n ∧ X n 1 ω = 0 ∧ X n 2 ω = 0} ⊆
        {ω | F n ω < c₀ ∧ X n 1 ω = 0 ∧ X n 2 ω = 0} :=
      fun _ hω => ⟨hω.1.trans hepsn, hω.2⟩
    have hle := (div_le_div_of_nonneg_right (measureReal_mono hsub) hsimp_pos.le).trans_lt hn
    have hnn : 0 ≤ (μ n).real {ω | F n ω < eps n ∧ X n 1 ω = 0 ∧ X n 2 ω = 0} /
        (μ n).real {ω | X n 1 ω = 0 ∧ X n 2 ω = 0} :=
      div_nonneg measureReal_nonneg hsimp_pos.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]; exact hle
  · obtain ⟨c₀, hc₀, hlt⟩ := hlower_const η hη
    filter_upwards [hlt, hF_meas, hX_meas, hsimp_lim.eventually (lt_mem_nhds hp2_pos)] with
      n hn hFm hXm hsimp_pos
    let S : Set (Ω n) := {ω | X n 1 ω = 0 ∧ X n 2 ω = 0}
    let Pset : Set (Ω n) := {ω | 0 < F n ω ∧ X n 1 ω = 0 ∧ X n 2 ω = 0}
    let Nset : Set (Ω n) := {ω | F n ω ≤ 0 ∧ X n 1 ω = 0 ∧ X n 2 ω = 0}
    have hN_meas : MeasurableSet Nset :=
      (measurableSet_le hFm measurable_const).inter
        (((hXm 1 le_rfl) (measurableSet_singleton 0)).inter
          ((hXm 2 (by omega)) (measurableSet_singleton 0)))
    have hpart : (μ n).real S = (μ n).real Pset + (μ n).real Nset := by
      have hdisj : Disjoint Pset Nset :=
        Set.disjoint_left.mpr fun _ h1 h2 => by linarith [h1.1, h2.1]
      have hun : Pset ∪ Nset = S := by
        ext ω; simp only [Set.mem_union, Pset, Nset, S, Set.mem_ofPred_eq]
        constructor
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
        · intro h; rcases lt_or_ge 0 (F n ω) with hlt' | hle'
          · exact Or.inl ⟨hlt', h⟩
          · exact Or.inr ⟨hle', h⟩
      rw [← hun, measureReal_union hdisj hN_meas]
    have hN_sub : Nset ⊆ {ω | F n ω < c₀ ∧ X n 1 ω = 0 ∧ X n 2 ω = 0} :=
      fun _ hω => ⟨lt_of_le_of_lt hω.1 hc₀, hω.2⟩
    have hN_lt : (μ n).real Nset / (μ n).real S < η :=
      (div_le_div_of_nonneg_right (measureReal_mono hN_sub) hsimp_pos.le).trans_lt hn
    have hsum_div : (μ n).real Pset / (μ n).real S + (μ n).real Nset / (μ n).real S = 1 := by
      rw [← add_div, ← hpart, div_self hsimp_pos.ne']
    have hle1 : (μ n).real Pset / (μ n).real S ≤ 1 := by
      have : 0 ≤ (μ n).real Nset / (μ n).real S := div_nonneg measureReal_nonneg hsimp_pos.le
      linarith
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith

end Papers.arxiv_2610_40510
