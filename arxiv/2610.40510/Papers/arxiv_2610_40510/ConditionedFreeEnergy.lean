module
/- Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0). -/

public import Papers.arxiv_2610_40510.SpinModels

import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Conditional expectations of log partition functions

Switching concentration bounds the change in expectation on conditioning the configuration
model on simplicity or on absence of loops. The per-vertex change tends to zero.
-/

public section

namespace Papers.arxiv_2610_40510

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Finset ProbabilityTheory Papers.arxiv_2610_40510

/-- Explicit `L¹` Gaussian-tail constant `∑'_{j ≥ 0} (j + 1) · 2 exp(-c j²)` depending
only on `c`. -/
@[expose] noncomputable def gaussianL1Const (c : ℝ) : ℝ :=
  ∑' j : ℕ, ((j : ℝ) + 1) * (2 * Real.exp (-c * (j : ℝ) ^ 2))

theorem gaussianL1Const_nonneg (c : ℝ) : 0 ≤ gaussianL1Const c :=
  tsum_nonneg fun _ => by positivity

/-- A finite-space random variable with Gaussian tail `ℙ(|X - 𝔼 X| ≥ u) ≤ 2 exp(-c u² / n)` has
`L¹` deviation `𝔼|X - 𝔼 X| ≤ gaussianL1Const c · √n`, so conditioning on any event `A` of
positive probability shifts its mean by at most `(gaussianL1Const c / ℙ(A)) √n`. -/
theorem abs_integral_cond_sub_le_of_gaussian_tail {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {P : Measure α} [IsProbabilityMeasure P] {X : α → ℝ}
    {c : ℝ} {n : ℕ} (hc : 0 < c) (hn : 1 ≤ n)
    (htail : ∀ u ≥ 0, P.real {g | u ≤ |X g - ∫ τ, X τ ∂P|} ≤ 2 * Real.exp (-c * u ^ 2 / (n : ℝ)))
    {A : Set α} (hA : 0 < P.real A) :
    |∫ g, X g ∂(P[|A]) - ∫ τ, X τ ∂P| ≤ (gaussianL1Const c / P.real A) * Real.sqrt (n : ℝ) := by
  classical
  have := Fintype.ofFinite α
  have ha_pos : 0 < c / 2 := half_pos hc
  have hsum_f : Summable (fun j : ℕ => ((j : ℝ) + 1) * (2 * Real.exp (-c * (j : ℝ) ^ 2))) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_)
      ((summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha_pos))).mul_left
        (2 * Real.exp (c / 2) / (c / 2)))
    have hj_sq : (j : ℝ) ≤ (j : ℝ) ^ 2 := by exact_mod_cast (show j ≤ j ^ 2 by nlinarith)
    have hexp_sq : Real.exp (-c * (j : ℝ) ^ 2) ≤ Real.exp (-c * (j : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hlin : (c / 2) * ((j : ℝ) + 1) ≤ Real.exp ((c / 2) * ((j : ℝ) + 1)) :=
      le_trans (by linarith) (Real.add_one_le_exp _)
    have hmul : (c / 2) * (((j : ℝ) + 1) * Real.exp (-c * (j : ℝ))) ≤
        Real.exp (c / 2) * (Real.exp (-(c / 2))) ^ j := by
      rw [← Real.exp_nat_mul, ← Real.exp_add,
        show c / 2 + (j : ℝ) * -(c / 2) = (c / 2) * ((j : ℝ) + 1) + -c * (j : ℝ) by ring,
        Real.exp_add]
      calc (c / 2) * (((j : ℝ) + 1) * Real.exp (-c * (j : ℝ)))
          = ((c / 2) * ((j : ℝ) + 1)) * Real.exp (-c * (j : ℝ)) := by ring
        _ ≤ Real.exp ((c / 2) * ((j : ℝ) + 1)) * Real.exp (-c * (j : ℝ)) :=
            mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le
    rw [div_mul_eq_mul_div, le_div_iff₀ ha_pos]
    calc ((j : ℝ) + 1) * (2 * Real.exp (-c * (j : ℝ) ^ 2)) * (c / 2)
        = 2 * ((c / 2) * (((j : ℝ) + 1) * Real.exp (-c * (j : ℝ) ^ 2))) := by ring
      _ ≤ 2 * ((c / 2) * (((j : ℝ) + 1) * Real.exp (-c * (j : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexp_sq (by positivity)) ha_pos.le) (by norm_num)
      _ ≤ 2 * (Real.exp (c / 2) * (Real.exp (-(c / 2))) ^ j) :=
          mul_le_mul_of_nonneg_left hmul (by norm_num)
      _ = 2 * Real.exp (c / 2) * Real.exp (-(c / 2)) ^ j := by ring
  let E : ℝ := ∫ τ, X τ ∂P
  let s : ℝ := Real.sqrt (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hn_pos
  have hL1 : ∫ g, |X g - E| ∂P ≤ gaussianL1Const c * s := by
    let k : α → ℕ := fun g => Nat.floor (|X g - E| / s)
    let M : ℕ := Finset.univ.sup k + 1
    have hk_lt : ∀ g : α, k g ∈ Finset.range M := fun g =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ g)))
    rw [integral_fintype Integrable.of_finite,
      ← Finset.sum_fiberwise_of_maps_to (fun g _ => hk_lt g)]
    have hbucket : ∀ j ∈ Finset.range M,
        ∑ g ∈ Finset.univ.filter (fun g => k g = j), P.real {g} • |X g - E| ≤
          s * (((j : ℝ) + 1) * (2 * Real.exp (-c * (j : ℝ) ^ 2))) := fun j _ => by
      have hsum_p : ∑ g ∈ Finset.univ.filter (fun g => k g = j), P.real {g} =
          P.real {g | k g = j} := by
        rw [show ({g : α | k g = j} : Set α) =
            ⋃ g ∈ Finset.univ.filter (fun g => k g = j), ({g} : Set α) by ext g; simp,
          measureReal_biUnion_finset (fun _ _ _ _ hne => Set.disjoint_singleton.mpr hne)
            (fun g _ => measurableSet_singleton g)]
      have hsub : {g : α | k g = j} ⊆ {g : α | (j : ℝ) * s ≤ |X g - E|} := fun g hg =>
        (le_div_iff₀ hs_pos).mp (hg ▸ Nat.floor_le (div_nonneg (abs_nonneg _) hs_pos.le))
      have htail_j := htail ((j : ℝ) * s) (mul_nonneg (Nat.cast_nonneg j) hs_pos.le)
      rw [show -c * ((j : ℝ) * s) ^ 2 / (n : ℝ) = -c * (j : ℝ) ^ 2 by
        rw [mul_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']] at htail_j
      calc ∑ g ∈ Finset.univ.filter (fun g => k g = j), P.real {g} • |X g - E|
          ≤ ∑ g ∈ Finset.univ.filter (fun g => k g = j), (((j : ℝ) + 1) * s) * P.real {g} :=
            Finset.sum_le_sum fun g hg => by
              have hle : |X g - E| ≤ ((j : ℝ) + 1) * s := ((div_lt_iff₀ hs_pos).mp
                ((Finset.mem_filter.mp hg).2 ▸ Nat.lt_floor_add_one _)).le
              rw [smul_eq_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hle measureReal_nonneg
        _ = (((j : ℝ) + 1) * s) * P.real {g | k g = j} := by rw [← Finset.mul_sum, hsum_p]
        _ ≤ (((j : ℝ) + 1) * s) * (2 * Real.exp (-c * (j : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left ((measureReal_mono hsub).trans htail_j) (by positivity)
        _ = s * (((j : ℝ) + 1) * (2 * Real.exp (-c * (j : ℝ) ^ 2))) := by ring
    calc ∑ j ∈ Finset.range M, ∑ g ∈ Finset.univ.filter (fun g => k g = j), P.real {g} • |X g - E|
        ≤ s * ∑ j ∈ Finset.range M, ((j : ℝ) + 1) * (2 * Real.exp (-c * (j : ℝ) ^ 2)) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hbucket
      _ ≤ s * gaussianL1Const c := mul_le_mul_of_nonneg_left
          (hsum_f.sum_le_tsum (Finset.range M) fun _ _ => by positivity) hs_pos.le
      _ = gaussianL1Const c * s := mul_comm s _
  have hPA_ne : P A ≠ 0 := fun h0 => hA.ne' (by rw [Measure.real, h0, ENNReal.toReal_zero])
  have : IsProbabilityMeasure (P[|A]) := cond_isProbabilityMeasure hPA_ne
  have hsub_eq : ∫ g, X g ∂(P[|A]) - E = (P.real A)⁻¹ * ∫ g in A, (X g - E) ∂P := by
    have h1 : ∫ g, X g ∂(P[|A]) - E = ∫ g, (X g - E) ∂(P[|A]) := by
      rw [integral_sub Integrable.of_finite (integrable_const E), integral_const,
        probReal_univ, one_smul]
    rw [h1, ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]; rfl
  rw [hsub_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hA.le)]
  calc (P.real A)⁻¹ * |∫ g in A, (X g - E) ∂P|
      ≤ (P.real A)⁻¹ * ∫ g in A, |X g - E| ∂P :=
        mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun g => X g - E)) (inv_nonneg.mpr hA.le)
    _ ≤ (P.real A)⁻¹ * ∫ g, |X g - E| ∂P :=
        mul_le_mul_of_nonneg_left
          (setIntegral_le_integral Integrable.of_finite (ae_of_all _ fun _ => abs_nonneg _))
          (inv_nonneg.mpr hA.le)
    _ ≤ (P.real A)⁻¹ * (gaussianL1Const c * s) :=
        mul_le_mul_of_nonneg_left hL1 (inv_nonneg.mpr hA.le)
    _ = (gaussianL1Const c / P.real A) * s := by ring

/-- Expectation of a simple-graph functional `Y` under `rrgMeasure d n` equals the conditional
expectation of any pairing-level lift `X` under `cmMeasure d n` given `IsSimplePairing`. -/
theorem integral_rrg_eq_integral_cond_simple {d n : ℕ}
    {X : RegPairing d n → ℝ} {Y : SimpleGraph (Fin n) → ℝ}
    (hXY : ∀ g : RegPairing d n, SimpleGraph.IsSimplePairing g →
      X g = Y (SimpleGraph.pairingToSimpleGraph g)) :
    ∫ G, Y G ∂rrgMeasure d n =
      ∫ g, X g ∂((cmMeasure d n)[|{σ : RegPairing d n | SimpleGraph.IsSimplePairing σ}]) := by
  classical
  have hYmeas : Measurable Y := fun s _ => (Set.toFinite (Y ⁻¹' s)).measurableSet
  rw [← map_cond_isSimplePairing_cmMeasure d n,
    integral_map (measurable_of_countable _).aemeasurable hYmeas.aestronglyMeasurable]
  refine integral_congr_ae ?_
  have h1 : ∀ᵐ g ∂((cmMeasure d n)[|{σ : RegPairing d n | SimpleGraph.IsSimplePairing σ}]),
      SimpleGraph.IsSimplePairing g := by
    rw [ae_iff, ProbabilityTheory.cond, smul_apply,
      Measure.restrict_apply MeasurableSet.of_discrete,
      show ({g : RegPairing d n | ¬ SimpleGraph.IsSimplePairing g} ∩
        {σ : RegPairing d n | SimpleGraph.IsSimplePairing σ}) = ∅ by ext g; simp,
      measure_empty, smul_zero]
  exact h1.mono fun g hg => (hXY g hg).symm

/-- A Gaussian switching tail transfers a configuration-model upper bound to any event
containing every simple pairing. In particular this covers the loop-free law of Appendix A.4. -/
theorem conditional_free_energy_upper {d : ℕ} (hd : 3 ≤ d)
    {X : ∀ n, RegPairing d n → ℝ} {c : ℝ} (hc : 0 < c)
    (htail : ∀ n ≥ 1, ∀ u ≥ 0,
      (cmMeasure d n).real {g | u ≤ |X n g - ∫ τ, X n τ ∂cmMeasure d n|} ≤
        2 * Real.exp (-c * u ^ 2 / (n : ℝ)))
    {L : ℝ} (hcm : ∀ ε > 0, ∀ᶠ (n : ℕ) in admissibleFilter d,
      (1 / (n : ℝ)) * (∫ g, X n g ∂cmMeasure d n) ≤ L + ε)
    (A : ∀ n, Set (RegPairing d n))
    (hA : ∀ n g, SimpleGraph.IsSimplePairing g → g ∈ A n)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ (n : ℕ) in admissibleFilter d, (1 / (n : ℝ)) *
      (∫ g, X n g ∂((cmMeasure d n)[|A n])) ≤ L + ε := by
  obtain ⟨p₀, hp₀, hsimp⟩ := simplicity_prob_lower hd
  have hsqrt : Tendsto (fun n : ℕ => (gaussianL1Const c / p₀) / Real.sqrt (n : ℝ))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _),
    Filter.mem_inf_of_left hsimp,
    Filter.mem_inf_of_left (hsqrt.eventually (gt_mem_nhds (half_pos hε))),
    hcm _ (half_pos hε)] with n ha hs he hn
  change AdmissibleN d n at ha
  have hpos : 1 ≤ n := by have := ha.2.1; omega
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hpos
  have hroot := Real.sqrt_pos.mpr hp
  have hprob : IsProbabilityMeasure (cmMeasure d n) := isProbabilityMeasure_cmMeasure ha
  have hb : p₀ ≤ (cmMeasure d n).real (A n) :=
    (hs ha).trans (measureReal_mono (fun g hg => hA n g hg))
  have hdev := (le_abs_self _).trans
    (abs_integral_cond_sub_le_of_gaussian_tail hc hpos (htail n hpos) (hp₀.trans_le hb))
  have hu : (gaussianL1Const c / (cmMeasure d n).real (A n)) * Real.sqrt (n : ℝ) ≤
      gaussianL1Const c / p₀ * Real.sqrt (n : ℝ) :=
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (gaussianL1Const_nonneg c) hp₀ hb) hroot.le
  have hi := mul_le_mul_of_nonneg_left (hdev.trans hu) (by positivity : 0 ≤ 1 / (n : ℝ))
  have heq : 1 / (n : ℝ) * (gaussianL1Const c / p₀ * Real.sqrt (n : ℝ)) =
      (gaussianL1Const c / p₀) / Real.sqrt (n : ℝ) := by
    field_simp
    rw [Real.sq_sqrt hp.le, mul_comm]
  rw [heq] at hi
  linarith

/-- Transfer a bound on the expected log partition function to simple regular graphs. -/
theorem rrg_free_energy_upper {d : ℕ} (hd : 3 ≤ d)
    {X : ∀ n, RegPairing d n → ℝ} {Y : ∀ n, SimpleGraph (Fin n) → ℝ}
    (hXY : ∀ n (g : RegPairing d n), SimpleGraph.IsSimplePairing g →
      X n g = Y n (SimpleGraph.pairingToSimpleGraph g))
    {c : ℝ} (hc : 0 < c)
    (htail : ∀ n ≥ 1, ∀ u ≥ 0,
      (cmMeasure d n).real {g | u ≤ |X n g - ∫ τ, X n τ ∂cmMeasure d n|} ≤
        2 * Real.exp (-c * u ^ 2 / (n : ℝ)))
    {L : ℝ} (hcm : ∀ ε > 0, ∀ᶠ (n : ℕ) in admissibleFilter d,
      (1 / (n : ℝ)) * (∫ g, X n g ∂cmMeasure d n) ≤ L + ε)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ (n : ℕ) in admissibleFilter d,
      (1 / (n : ℝ)) * (∫ G, Y n G ∂rrgMeasure d n) ≤ L + ε := by
  filter_upwards [conditional_free_energy_upper hd hc htail hcm
    (fun _ => {g | SimpleGraph.IsSimplePairing g}) (fun _ _ h => h) ε hε] with n hn
  rwa [integral_rrg_eq_integral_cond_simple (hXY n)]

end Papers.arxiv_2610_40510
