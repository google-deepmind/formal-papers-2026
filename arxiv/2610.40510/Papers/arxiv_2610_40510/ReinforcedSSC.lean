module

public import Papers.arxiv_2610_40510.HolomorphicRSSC
public import Papers.arxiv_2610_40510.JansonSSC

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Reinforced Small Subgraph Conditioning (Theorem 3.2)

This module formalizes Section 3 (Theorem 3.2, `thm:reinforced-ssc`) of:
Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
*Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold*,
arXiv:2610.40510v2 (2026).

## Main declarations

* `Papers.arxiv_2610_40510.isTightMeasureSet_pi_nat_of_tendsto_poisson`: tightness of the
  infinite short-cycle count vector `(X_{ℓ,n})_{ℓ≥1}` in `ℕ → ℕ` from `(B1)`.
* `Papers.arxiv_2610_40510.delta_im_eq_zero_of_B2`: reality of the short-cycle factors
  `δ ℓ t` on `I` under `(B0)` and complex `(B2)`.
* `Papers.arxiv_2610_40510.reinforced_small_subgraph_conditioning` (Theorem 3.2): combines
  Lemma 3.4 (`cycle_product_well_defined_and_nonvanishing`), Lemma 3.5 (`holomorphic_tightness`),
  Prokhorov compactness, Theorem 3.6 (`janson_small_subgraph_conditioning`) on a real open
  interval `I ⊆ D ∩ ℝ`, and the identity theorem to establish joint weak convergence
  `(F_n, (X_{ℓ,n})_{ℓ≥1}) ⇒ (W, (Z_ℓ)_{ℓ≥1})` in `HoloSpace D × (ℕ → ℕ)`, marginal weak
  convergence `F_n ⇒ W` in `HoloSpace D`, and conditional zero-freeness on every compact subset
  `K ⊆ D` given `X_{1,n} = X_{2,n} = 0`.
* `Papers.arxiv_2610_40510.reinforced_small_subgraph_conditioning_zero_free`: convenience wrapper
  directly yielding conditional zero-freeness on compact subsets `K ⊆ D` (in both probability `→ 1`
  and failure probability `→ 0` forms) from eventual measurability of `F n` and `X n ℓ`.
-/

public section

open Complex Filter MeasureTheory Metric ProbabilityTheory Set TopologicalSpace Topology
open TauCeti.HolomorphicFunctions
  (analyticOnNhd_extend differentiableOn_extend extend extend_apply)
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2610_40510

/-! ### Section 1: Tightness on `ℕ → ℕ`, Product Tightness, and Ultrafilter Prokhorov -/

private theorem tendsto_sum_natBox_poissonPointProb' {lam : ℕ → ℝ}
    (hlam : ∀ ℓ ≥ 1, 0 ≤ lam ℓ) (m : ℕ) :
    Tendsto (fun M => ∑ c ∈ Fintype.piFinset (fun _ : Fin m => Finset.range M),
      poissonPointProb lam m c) atTop (𝓝 1) := by
  have hfac : ∀ M, ∑ c ∈ Fintype.piFinset (fun _ : Fin m => Finset.range M),
      poissonPointProb lam m c =
      ∏ i : Fin m, ∑ k ∈ Finset.range M,
        Real.exp (-lam (i.1 + 1)) * lam (i.1 + 1) ^ k / (k.factorial : ℝ) := fun M => by
    simp only [poissonPointProb]
    exact Finset.sum_prod_piFinset (Finset.range M) fun (i : Fin m) (k : ℕ) =>
      Real.exp (-lam (i.1 + 1)) * lam (i.1 + 1) ^ k / (k.factorial : ℝ)
  simp_rw [hfac]
  rw [show (1 : ℝ) = ∏ _ : Fin m, (1 : ℝ) by simp]
  refine tendsto_finsetProd Finset.univ fun i _ => ?_
  have ha := hlam (i.1 + 1) (Nat.succ_le_succ (Nat.zero_le _))
  have h1 := hasSum_one_poissonMeasure (Real.toNNReal (lam (i.1 + 1)))
  rw [Real.coe_toNNReal _ ha] at h1
  exact h1.tendsto_sum_nat

/-- Under `(B1)`, the laws of the infinite cycle-count vectors `(X_{ℓ,n})_{ℓ≥1}` form a tight
family of probability measures on `ℕ → ℕ`. -/
theorem isTightMeasureSet_pi_nat_of_tendsto_poisson {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X : ∀ n, ℕ → Ω n → ℕ} {lam : ℕ → ℝ} {n₀ : ℕ}
    (hlam : ∀ ℓ ≥ 1, 0 ≤ lam ℓ)
    (hX_meas : ∀ n ≥ n₀, ∀ ℓ ≥ 1, Measurable (X n ℓ))
    (hB1 : ∀ (m : ℕ) (c : Fin m → ℕ),
      Tendsto (fun n => (μ n).real {ω | ∀ i : Fin m, X n (i.1 + 1) ω = c i})
        atTop (𝓝 (poissonPointProb lam m c))) :
    IsTightMeasureSet
      {ν : Measure (ℕ → ℕ) | ∃ n ≥ n₀, ν = (μ n).map (fun ω k => X n (k + 1) ω)} := by
  classical
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]; intro ε hε
  by_cases hε_top : ε = ⊤
  · subst hε_top; exact ⟨∅, isCompact_empty, fun _ _ => le_top⟩
  let δ : ℝ := ε.toReal; have hδ_pos : 0 < δ := ENNReal.toReal_pos hε.ne' hε_top
  have hM_exists : ∀ k : ℕ, ∃ M : ℕ, ∀ n ≥ n₀,
      μ n {ω | M ≤ X n (k + 1) ω} ≤ ENNReal.ofReal (δ * (1 / 2 : ℝ) ^ (k + 1)) := by
    intro k
    let η : ℝ := δ * (1 / 2 : ℝ) ^ (k + 1); have hη_pos : 0 < η := by positivity
    obtain ⟨M₀, hM₀⟩ := ((tendsto_sum_natBox_poissonPointProb' hlam (k + 1)).eventually
      (lt_mem_nhds (sub_lt_self 1 hη_pos))).exists
    let B : Finset (Fin (k + 1) → ℕ) := Fintype.piFinset fun _ => Finset.range M₀
    have hB_lim : Tendsto (fun n => ∑ c ∈ B,
        (μ n).real {ω | ∀ i : Fin (k + 1), X n (i.1 + 1) ω = c i}) atTop
        (𝓝 (∑ c ∈ B, poissonPointProb lam (k + 1) c)) :=
      tendsto_finsetSum B fun c _ => hB1 (k + 1) c
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hB_lim.eventually (lt_mem_nhds hM₀))
    let N₂ : ℕ := max n₀ N₁
    have htail : ∀ n ≥ N₂, μ n {ω | M₀ ≤ X n (k + 1) ω} ≤ ENNReal.ofReal η := by
      intro n hn
      have hn0 : n ≥ n₀ := (le_max_left n₀ N₁).trans hn
      have hn1 : n ≥ N₁ := (le_max_right n₀ N₁).trans hn
      have hXm : Measurable (fun ω (i : Fin (k + 1)) => X n (i.1 + 1) ω) :=
        Measurable.of_eval fun i => hX_meas n hn0 (i.1 + 1) (Nat.succ_le_succ (Nat.zero_le _))
      have hsub : {ω | M₀ ≤ X n (k + 1) ω} ⊆
          {ω | (fun i : Fin (k + 1) => X n (i.1 + 1) ω) ∈ B}ᶜ := fun ω hω hmem => by
        have hlt : X n (k + 1) ω < M₀ := by
          have := (Fintype.mem_piFinset.mp hmem) ⟨k, Nat.lt_succ_self k⟩
          simpa using this
        exact not_lt_of_ge hω hlt
      have hB_meas : MeasurableSet {ω | (fun i : Fin (k + 1) => X n (i.1 + 1) ω) ∈ B} :=
        hXm B.finite_toSet.measurableSet
      have hsum_eq : (μ n).real {ω | (fun i : Fin (k + 1) => X n (i.1 + 1) ω) ∈ B} =
          ∑ c ∈ B, (μ n).real {ω | ∀ i : Fin (k + 1), X n (i.1 + 1) ω = c i} := by
        have hbi : {ω | (fun i : Fin (k + 1) => X n (i.1 + 1) ω) ∈ B} =
            ⋃ c ∈ B, {ω | ∀ i : Fin (k + 1), X n (i.1 + 1) ω = c i} := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
          exact ⟨fun h => ⟨_, h, fun _ => rfl⟩, fun ⟨c, hc, h⟩ => (funext h) ▸ hc⟩
        rw [hbi, measureReal_biUnion_finset
          (fun c₁ _ c₂ _ hne => Set.disjoint_left.mpr fun _ h1 h2 =>
            hne ((funext h1).symm.trans (funext h2)))
          (fun c _ => by
            rw [show {ω | ∀ i : Fin (k + 1), X n (i.1 + 1) ω = c i} =
              (fun ω (i : Fin (k + 1)) => X n (i.1 + 1) ω) ⁻¹' {c} by ext; simp [funext_iff]]
            exact hXm (measurableSet_singleton c))]
      have hcompl_lt : (μ n).real {ω | (fun i : Fin (k + 1) => X n (i.1 + 1) ω) ∈ B}ᶜ < η := by
        rw [probReal_compl_eq_one_sub hB_meas, hsum_eq]; linarith [hN₁ n hn1]
      have hle_real : (μ n).real {ω | M₀ ≤ X n (k + 1) ω} ≤ η :=
        (measureReal_mono hsub).trans hcompl_lt.le
      rw [← ENNReal.ofReal_toReal (measure_ne_top (μ n) _)]
      exact ENNReal.ofReal_le_ofReal hle_real
    have hfin : ∀ n ≥ n₀, ∃ r : ℕ, μ n {ω | r ≤ X n (k + 1) ω} ≤ ENNReal.ofReal η := by
      intro n hn0
      have ht := tendsto_measure_iInter_atTop (μ := μ n) (s := fun r : ℕ => {ω | r ≤ X n (k + 1) ω})
        (fun r => (measurableSet_le measurable_const
          (hX_meas n hn0 (k + 1) (Nat.succ_le_succ (Nat.zero_le _)))).nullMeasurableSet)
        (fun _ _ hr _ hω => hr.trans hω) ⟨0, measure_ne_top (μ n) _⟩
      have hempty : (⋂ r : ℕ, {ω | r ≤ X n (k + 1) ω}) = ∅ := by
        ext ω; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_forall, not_le]
        exact ⟨X n (k + 1) ω + 1, Nat.lt_succ_self _⟩
      rw [hempty, measure_empty] at ht
      obtain ⟨r, hr⟩ := (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη_pos))).exists
      exact ⟨r, hr.le⟩
    let rFin : ℕ → ℕ := fun n => if h : n₀ ≤ n then (hfin n h).choose else 0
    let M : ℕ := max M₀ (∑ n ∈ Finset.range N₂, rFin n)
    refine ⟨M, fun n hn => ?_⟩
    by_cases hN2 : N₂ ≤ n
    · refine (measure_mono (show {ω | M ≤ X n (k + 1) ω} ⊆ {ω | M₀ ≤ X n (k + 1) ω} from
        fun _ hω => Set.mem_ofPred_eq.mpr
          ((le_max_left M₀ _).trans (Set.mem_ofPred_eq.mp hω)))).trans (htail n hN2)
    · have hle : rFin n ≤ M :=
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (not_le.mp hN2))).trans (le_max_right _ _)
      refine (measure_mono (show {ω | M ≤ X n (k + 1) ω} ⊆ {ω | rFin n ≤ X n (k + 1) ω} from
        fun _ hω => Set.mem_ofPred_eq.mpr
          (hle.trans (Set.mem_ofPred_eq.mp hω)))).trans ?_
      simp only [rFin, hn, ↓reduceDIte]; exact (hfin n hn).choose_spec
  choose M hM_bound using hM_exists
  let C : Set (ℕ → ℕ) := Set.univ.pi fun k : ℕ => {r : ℕ | r < M k}
  have hC_comp : IsCompact C := isCompact_univ_pi fun k => (Set.finite_lt_nat (M k)).isCompact
  have hC_meas : MeasurableSet C := hC_comp.isClosed.measurableSet
  refine ⟨C, hC_comp, ?_⟩; rintro _ ⟨n, hn, rfl⟩
  have hmeas_X : Measurable (fun ω k => X n (k + 1) ω) :=
    Measurable.of_eval fun k => hX_meas n hn (k + 1) (Nat.succ_le_succ (Nat.zero_le _))
  rw [Measure.map_apply hmeas_X hC_meas.compl]
  have hpre : (fun ω k => X n (k + 1) ω) ⁻¹' Cᶜ = ⋃ k : ℕ, {ω | M k ≤ X n (k + 1) ω} := by
    ext ω; simp [C]
  rw [hpre]
  have hgeom : HasSum (fun k : ℕ => δ * (1 / 2 : ℝ) ^ (k + 1)) δ :=
    (by simpa [one_div, show δ * (1 / 2 : ℝ) * 2 = δ by ring] using
      hasSum_geometric_two.mul_left (δ * (1 / 2 : ℝ)) :
      HasSum (fun k : ℕ => δ * (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) δ).congr_fun fun k => by ring
  calc μ n (⋃ k : ℕ, {ω | M k ≤ X n (k + 1) ω})
      ≤ ∑' k : ℕ, μ n {ω | M k ≤ X n (k + 1) ω} := measure_iUnion_le _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (δ * (1 / 2 : ℝ) ^ (k + 1)) :=
        tsum_le_tsum fun k => hM_bound k n hn
    _ = ENNReal.ofReal (∑' k : ℕ, δ * (1 / 2 : ℝ) ^ (k + 1)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hgeom.summable).symm
    _ = ε := by rw [hgeom.tsum_eq, ENNReal.ofReal_toReal hε_top]

/-- Tightness of joint pushforward laws on a product of Hausdorff Borel spaces follows from
tightness of the two marginals. -/
private theorem isTightMeasureSet_prod_of_marginals {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} {α β : Type*}
    [TopologicalSpace α] [T2Space α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [TopologicalSpace β] [T2Space β] [MeasurableSpace β] [OpensMeasurableSpace β]
    {F : ∀ n, Ω n → α} {G : ∀ n, Ω n → β} {n₀ : ℕ}
    (hF : ∀ n ≥ n₀, Measurable (F n)) (hG : ∀ n ≥ n₀, Measurable (G n))
    (hT1 : IsTightMeasureSet {ν : Measure α | ∃ n ≥ n₀, ν = (μ n).map (F n)})
    (hT2 : IsTightMeasureSet {ν : Measure β | ∃ n ≥ n₀, ν = (μ n).map (G n)}) :
    IsTightMeasureSet
      {ν : Measure (α × β) | ∃ n ≥ n₀, ν = (μ n).map (fun ω => (F n ω, G n ω))} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hT1 hT2 ⊢
  intro ε hε
  by_cases hε_top : ε = ⊤
  · subst hε_top; exact ⟨∅, isCompact_empty, fun _ _ => le_top⟩
  have hhalf : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨K₁, hK₁, h1⟩ := hT1 (ε / 2) hhalf
  obtain ⟨K₂, hK₂, h2⟩ := hT2 (ε / 2) hhalf
  refine ⟨K₁ ×ˢ K₂, hK₁.prod hK₂, ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  rw [Measure.map_apply ((hF n hn).prodMk (hG n hn))
    (hK₁.isClosed.measurableSet.prod hK₂.isClosed.measurableSet).compl]
  have hsub : (fun ω => (F n ω, G n ω)) ⁻¹' (K₁ ×ˢ K₂)ᶜ ⊆ (F n ⁻¹' K₁ᶜ) ∪ (G n ⁻¹' K₂ᶜ) := by
    intro ω hω; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_prod, not_and_or] at hω
    exact hω
  calc μ n ((fun ω => (F n ω, G n ω)) ⁻¹' (K₁ ×ˢ K₂)ᶜ)
      ≤ μ n ((F n ⁻¹' K₁ᶜ) ∪ (G n ⁻¹' K₂ᶜ)) := measure_mono hsub
    _ ≤ μ n (F n ⁻¹' K₁ᶜ) + μ n (G n ⁻¹' K₂ᶜ) := measure_union_le _ _
    _ = ((μ n).map (F n)) K₁ᶜ + ((μ n).map (G n)) K₂ᶜ := by
        rw [Measure.map_apply (hF n hn) hK₁.isClosed.measurableSet.compl,
          Measure.map_apply (hG n hn) hK₂.isClosed.measurableSet.compl]
    _ ≤ ε / 2 + ε / 2 := add_le_add (h1 _ ⟨n, hn, rfl⟩) (h2 _ ⟨n, hn, rfl⟩)
    _ = ε := ENNReal.add_halves ε

/-- In any topological space, a sequence with compact closure whose ultrafilter limits along
`atTop` all equal `x₀` converges to `x₀`. -/
private theorem tendsto_of_isCompact_closure_of_unique_ultrafilter {X : Type*} [TopologicalSpace X]
    {f : ℕ → X} {x₀ : X} (hcomp : IsCompact (closure (Set.range f)))
    (huniq : ∀ (u : Ultrafilter ℕ) (x : X), (u : Filter ℕ) ≤ atTop → Tendsto f u (𝓝 x) → x = x₀) :
    Tendsto f atTop (𝓝 x₀) := by
  by_contra hnot
  rw [_root_.tendsto_nhds] at hnot; push Not at hnot
  obtain ⟨U, hU_open, hx₀U, hfreq⟩ := hnot
  let K : Set X := closure (Set.range f) ∩ Uᶜ
  have hK_comp : IsCompact K := hcomp.inter_right hU_open.isClosed_compl
  have hfreq' : ∃ᶠ n in atTop, f n ∉ U := fun h => hfreq (h.mono fun _ hn => not_not.mp hn)
  have hfreqK : ∃ᶠ n in atTop, f n ∈ K :=
    hfreq'.mono fun n hn => ⟨subset_closure (Set.mem_range_self n), hn⟩
  have hne : Filter.NeBot (atTop ⊓ Filter.principal (f ⁻¹' K)) :=
    Filter.frequently_iff_neBot.mp hfreqK
  let u : Ultrafilter ℕ := Ultrafilter.of (atTop ⊓ Filter.principal (f ⁻¹' K))
  have hu_top : (u : Filter ℕ) ≤ atTop := (Ultrafilter.of_le _).trans inf_le_left
  have hu_K : K ∈ Filter.map f u := by
    rw [Filter.mem_map]
    exact (Ultrafilter.of_le _) (Filter.mem_inf_of_right (Filter.mem_principal_self _))
  obtain ⟨x, hxK, hxu⟩ := hK_comp.ultrafilter_le_nhds' (u.map f) hu_K
  exact hxK.2 (huniq u x hu_top hxu ▸ hx₀U)

/-- A probability measure on `ℕ → ℕ` whose finite-prefix point probabilities match
`poissonPointProb lam m c` equals `poissonProductMeasure lam`. -/
private theorem eq_poissonProductMeasure_of_forall_prefix {Q : Measure (ℕ → ℕ)}
    [IsProbabilityMeasure Q] {lam : ℕ → ℝ} (hlam : ∀ ℓ ≥ 1, 0 ≤ lam ℓ)
    (hQ : ∀ (m : ℕ) (c : Fin m → ℕ),
      Q.real {z : ℕ → ℕ | ∀ i : Fin m, z i = c i} = poissonPointProb lam m c) :
    Q = poissonProductMeasure lam := by
  let P0 := poissonProductMeasure lam
  have hprefix_eq : ∀ m : ℕ,
      Q.map (fun z (i : Fin m) => z i.1) = P0.map (fun z (i : Fin m) => z i.1) := by
    intro m
    let π : (ℕ → ℕ) → (Fin m → ℕ) := fun z i => z i.1
    have hπ : Measurable π := Measurable.of_eval fun i => measurable_pi_apply i.1
    have hsing : ∀ c : Fin m → ℕ, (Q.map π) {c} = (P0.map π) {c} := fun c => by
      have hpre : π ⁻¹' {c} = {z : ℕ → ℕ | ∀ i : Fin m, z i.1 = c i} := by
        ext z; simp [π, funext_iff]
      rw [Measure.map_apply hπ (measurableSet_singleton c),
        Measure.map_apply hπ (measurableSet_singleton c), hpre,
        ← ENNReal.ofReal_toReal (measure_ne_top Q _),
        ← ENNReal.ofReal_toReal (measure_ne_top P0 _)]
      change ENNReal.ofReal (Q.real _) = ENNReal.ofReal (P0.real _)
      rw [hQ m c]
      have hP0 : P0.real {z : ℕ → ℕ | ∀ i : Fin m, z i.1 = c i} = poissonPointProb lam m c :=
        measureReal_prefix_eq_poissonPointProb hlam (Z := fun (ℓ : ℕ) (z : ℕ → ℕ) => z (ℓ - 1))
          (fun _ _ => measurable_pi_apply _) (iIndepFun_poissonProductMeasure lam)
          (fun ℓ hℓ => by
            have h1 : ℓ - 1 + 1 = ℓ := Nat.sub_add_cancel hℓ
            simpa [h1] using hasLaw_eval_poissonProductMeasure lam (ℓ - 1)) m c
      rw [hP0]
    refine Measure.ext fun s _ => ?_
    have hs_eq : s = ⋃ c ∈ s, ({c} : Set (Fin m → ℕ)) := by ext c; simp
    rw [hs_eq, measure_biUnion (Set.to_countable s)
      (fun c₁ _ c₂ _ hne => Set.disjoint_singleton.mpr hne)
      (fun c _ => measurableSet_singleton c),
      measure_biUnion (Set.to_countable s)
      (fun c₁ _ c₂ _ hne => Set.disjoint_singleton.mpr hne)
      (fun c _ => measurableSet_singleton c)]
    exact tsum_congr fun c => hsing c.1
  refine Measure.eq_infinitePi _ fun s t _ => ?_
  let m : ℕ := s.sup id + 1
  let π : (ℕ → ℕ) → (Fin m → ℕ) := fun z i => z i.1
  have hπ : Measurable π := Measurable.of_eval fun i => measurable_pi_apply i.1
  let E : Set (Fin m → ℕ) := {c | ∀ i : Fin m, i.1 ∈ s → c i ∈ t i.1}
  have hE_meas : MeasurableSet E := Set.to_countable E |>.measurableSet
  have hpre : (s : Set ℕ).pi t = π ⁻¹' E := by
    ext z; simp only [Set.mem_pi, Finset.mem_coe, Set.mem_preimage, E, Set.mem_ofPred_eq, π]
    refine ⟨fun h i hi => h i.1 hi, fun h k hk => ?_⟩
    have hkm : k < m := Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
    exact h ⟨k, hkm⟩ hk
  rw [hpre, ← Measure.map_apply hπ hE_meas, hprefix_eq m, Measure.map_apply hπ hE_meas, ← hpre]
  exact Measure.infinitePi_pi _ fun _ _ => MeasurableSet.of_discrete

/-- Under `(B0)` and complex `(B2)`, every short-cycle factor `δ ℓ` is real-valued on `I`. -/
theorem delta_im_eq_zero_of_B2 {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)}
    {D : Opens ℂ} {I : Set ℝ} {F : ∀ n, Ω n → HoloSpace D}
    {X : ∀ n, ℕ → Ω n → ℕ} {lam : ℕ → ℝ} {δ : ℕ → ℂ → ℂ}
    (hlam : ∀ ℓ ≥ 1, 0 < lam ℓ)
    (hF_real : ∀ t ∈ I, ∀ᶠ n in atTop, ∀ᵐ ω ∂μ n,
      (extend (F n ω) (t : ℂ)).im = 0 ∧ 0 ≤ (extend (F n ω) (t : ℂ)).re)
    (hB2 : ∀ t ∈ I, ∀ (m : ℕ) (j : Fin m → ℕ),
      (∀ᶠ n in atTop, Integrable (fun ω =>
        extend (F n ω) (t : ℂ) *
          (∏ i : Fin m, ((X n (i.1 + 1) ω).descFactorial (j i) : ℝ) : ℂ)) (μ n)) ∧
      Tendsto (fun n => ∫ ω,
        extend (F n ω) (t : ℂ) *
          (∏ i : Fin m, ((X n (i.1 + 1) ω).descFactorial (j i) : ℝ) : ℂ) ∂μ n)
        atTop (𝓝 (∏ i : Fin m, ((lam (i.1 + 1) : ℂ) * (1 + δ (i.1 + 1) (t : ℂ))) ^ j i)))
    {t : ℝ} (ht : t ∈ I) {ℓ : ℕ} (hℓ : ℓ ≥ 1) :
    (δ ℓ (t : ℂ)).im = 0 := by
  let i₀ : Fin ℓ := ⟨ℓ - 1, by omega⟩
  let j : Fin ℓ → ℕ := fun i => if i = i₀ then 1 else 0
  have hprod : ∏ i : Fin ℓ, ((lam (i.1 + 1) : ℂ) * (1 + δ (i.1 + 1) (t : ℂ))) ^ j i =
      (lam ℓ : ℂ) * (1 + δ ℓ (t : ℂ)) := by
    rw [Finset.prod_eq_single i₀]
    · have hi₀ : i₀.1 + 1 = ℓ := by simp [i₀]; omega
      simp [j, hi₀]
    · intro i _ hne; simp [j, hne]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have hlim := Complex.continuous_im.continuousAt.tendsto.comp (hB2 t ht ℓ j).2
  rw [hprod] at hlim
  have hev0 : ∀ᶠ n in atTop,
      (∫ ω, extend (F n ω) (t : ℂ) *
        (∏ i : Fin ℓ, ((X n (i.1 + 1) ω).descFactorial (j i) : ℝ) : ℂ) ∂μ n).im = 0 := by
    filter_upwards [hF_real t ht, (hB2 t ht ℓ j).1] with n hreal hint
    have hcomm := Complex.imCLM.integral_comp_comm hint
    change (∫ ω, extend (F n ω) (t : ℂ) *
      (∏ i : Fin ℓ, ((X n (i.1 + 1) ω).descFactorial (j i) : ℝ) : ℂ) ∂μ n).im = 0
    rw [← Complex.imCLM_apply, ← hcomm]
    have hae : (fun ω => Complex.imCLM (extend (F n ω) (t : ℂ) *
        (∏ i : Fin ℓ, ((X n (i.1 + 1) ω).descFactorial (j i) : ℝ) : ℂ))) =ᵐ[μ n]
        fun _ => (0 : ℝ) :=
      hreal.mono fun ω hω => by
        dsimp only
        rw [Complex.imCLM_apply, ← Complex.ofReal_prod, Complex.mul_im, Complex.ofReal_im,
          mul_zero, zero_add, hω.1, zero_mul]
    rw [integral_congr_ae hae, integral_zero]
  have him0 : ((lam ℓ : ℂ) * (1 + δ ℓ (t : ℂ))).im = 0 :=
    tendsto_nhds_unique (hlim.congr' (hev0.mono fun _ h => h)) tendsto_const_nhds
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
    Complex.one_im, zero_add, zero_mul, add_zero] at him0
  exact (mul_eq_zero.mp him0).resolve_left (hlam ℓ hℓ).ne'

/-! ### Section 2: Helpers for Ultrafilter Identification and Conditional Zero-Freeness -/

/-- Almost-everywhere transport along a measurable map whose pushforward equals `ν`. -/
private theorem ae_comp_of_map_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : Measurable f)
    (hmap : μ.map f = ν) {p : β → Prop} (hp : ∀ᵐ y ∂ν, p y) :
    ∀ᵐ x ∂μ, p (f x) := by
  obtain ⟨s, hs_sub, hs_meas, hs_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  rw [ae_iff]
  refine measure_mono_null (show {x | ¬ p (f x)} ⊆ f ⁻¹' s from fun x hx => hs_sub hx) ?_
  rw [← Measure.map_apply hf hs_meas, hmap]
  exact hs_zero

/-- Construct a `[0, 1]`-valued bounded continuous function from a continuous map into `[0, 1]`. -/
private noncomputable def bcfZeroOne {α : Type*} [TopologicalSpace α] (f : α → ℝ)
    (hf : Continuous f) (h01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : α →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨f, hf⟩ 1 fun x y => by
    dsimp only [ContinuousMap.coe_mk]
    rw [Real.dist_eq, abs_le]
    have hx := h01 x; have hy := h01 y
    constructor <;> linarith

private theorem bcfZeroOne_apply {α : Type*} [TopologicalSpace α] (f : α → ℝ)
    (hf : Continuous f) (h01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (x : α) :
    bcfZeroOne f hf h01 x = f x := rfl

/-- At a real point `t ∈ D` where every `δ ℓ t` is real, the holomorphic partial product
`cycleProductPartial` coincides with the real partial product `realCycleProductPartial`. -/
private theorem extend_cycleProductPartial_ofReal {D : Opens ℂ} {lam : ℕ → ℝ}
    {δ : ℕ → ℂ → ℂ} (hδ : ∀ ℓ ≥ 1, DifferentiableOn ℂ (δ ℓ) D) {t : ℝ}
    (htD : (t : ℂ) ∈ (D : Set ℂ)) (hδ_im : ∀ ℓ ≥ 1, (δ ℓ (t : ℂ)).im = 0)
    (N : ℕ) (z : ℕ → ℕ) :
    extend (cycleProductPartial D lam δ hδ (fun ℓ w => w (ℓ - 1)) N z) (t : ℂ) =
      (realCycleProductPartial lam (fun ℓ => (δ ℓ (t : ℂ)).re)
        (fun ℓ w => w (ℓ - 1)) N z : ℂ) := by
  rw [extend_cycleProductPartial D lam δ hδ _ N z htD, realCycleProductPartial,
    Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hδeq : δ (j + 1) (t : ℂ) = ((δ (j + 1) (t : ℂ)).re : ℂ) :=
    Complex.ext rfl (hδ_im (j + 1) (Nat.succ_le_succ (Nat.zero_le _)))
  rw [hδeq]
  simp only [Complex.ofReal_re, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_add,
    Complex.ofReal_one, Complex.ofReal_exp, Complex.ofReal_neg, neg_mul]

/-- Continuous indicator of a finite prefix on `ℕ → ℕ`, pulled back to `HoloSpace D × (ℕ → ℕ)`. -/
private noncomputable def bcfPrefixInd {D : Opens ℂ} (m : ℕ) (c : Fin m → ℕ) :
    (HoloSpace D × (ℕ → ℕ)) →ᵇ ℝ :=
  bcfZeroOne
    (fun p : HoloSpace D × (ℕ → ℕ) => if (fun i : Fin m => p.2 i.1) = c then (1 : ℝ) else 0)
    ((continuous_of_discreteTopology (f := fun v : Fin m → ℕ => if v = c then (1 : ℝ) else 0)).comp
      ((continuous_pi fun i : Fin m => continuous_apply i.1).comp continuous_snd))
    (fun _ => by split_ifs <;> norm_num)

/-- From joint weak convergence `(F_n, (X_{ℓ,n})_{ℓ≥1}) ⇒ (W, (Z_ℓ)_{ℓ≥1})` and almost-sure
nonvanishing of `W` on `D` under `{Z_1 = Z_2 = 0}`, deduce conditional zero-freeness of `F_n` on
every compact subset `K ⊆ D` given `X_{1,n} = X_{2,n} = 0`. -/
private theorem reinforced_ssc_zero_free_of_weak {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {D : Opens ℂ} {F : ∀ n, Ω n → HoloSpace D} {X : ∀ n, ℕ → Ω n → ℕ}
    {lam : ℕ → ℝ} {n₀ : ℕ} {W : (ℕ → ℕ) → HoloSpace D}
    (hlam : ∀ ℓ ≥ 1, 0 < lam ℓ)
    (hF_meas : ∀ n ≥ n₀, Measurable (F n))
    (hX_meas : ∀ n ≥ n₀, ∀ ℓ ≥ 1, Measurable (X n ℓ))
    (hB1 : ∀ (m : ℕ) (c : Fin m → ℕ),
      Tendsto (fun n => (μ n).real {ω | ∀ i : Fin m, X n (i.1 + 1) ω = c i})
        atTop (𝓝 (poissonPointProb lam m c)))
    (hW_meas : Measurable W)
    (hW_nz : ∀ᵐ z ∂poissonProductMeasure lam,
      z 0 = 0 ∧ z 1 = 0 → ∀ w ∈ (D : Set ℂ), extend (W z) w ≠ 0)
    (hWeak : ∀ g : (HoloSpace D × (ℕ → ℕ)) →ᵇ ℝ,
      Tendsto (fun n => ∫ ω, g (F n ω, fun k => X n (k + 1) ω) ∂μ n) atTop
        (𝓝 (∫ z, g (W z, z) ∂poissonProductMeasure lam)))
    {K : Set ℂ} (hKD : K ⊆ (D : Set ℂ)) (hK : IsCompact K) :
    Tendsto (fun n =>
      (μ n).real {ω | (∀ z ∈ K, extend (F n ω) z ≠ 0) ∧ X n 1 ω = 0 ∧ X n 2 ω = 0} /
        (μ n).real {ω | X n 1 ω = 0 ∧ X n 2 ω = 0}) atTop (𝓝 1) ∧
    Tendsto (fun n =>
      (μ n).real {ω | (∃ z ∈ K, extend (F n ω) z = 0) ∧ X n 1 ω = 0 ∧ X n 2 ω = 0} /
        (μ n).real {ω | X n 1 ω = 0 ∧ X n 2 ω = 0}) atTop (𝓝 0) := by
  classical
  let P0 : Measure (ℕ → ℕ) := poissonProductMeasure lam
  let Z0 : ℕ → (ℕ → ℕ) → ℕ := fun ℓ z => z (ℓ - 1)
  have hZ0_meas : ∀ ℓ ≥ 1, Measurable (Z0 ℓ) := fun _ _ => measurable_pi_apply _
  have hZ0_indep : iIndepFun (fun k => Z0 (k + 1)) P0 := iIndepFun_poissonProductMeasure lam
  have hZ0_law : ∀ ℓ ≥ 1, HasLaw (Z0 ℓ) (poissonMeasure (Real.toNNReal (lam ℓ))) P0 :=
    fun ℓ hℓ => by
      have h1 : ℓ - 1 + 1 = ℓ := Nat.sub_add_cancel hℓ
      simpa [Z0, h1] using hasLaw_eval_poissonProductMeasure lam (ℓ - 1)
  have hsimp_eq : ∀ n, {ω | X n 1 ω = 0 ∧ X n 2 ω = 0} =
      {ω | ∀ i : Fin 2, X n (i.1 + 1) ω = (0 : Fin 2 → ℕ) i} := fun n => by
    ext ω; simp [Fin.forall_fin_two]
  have hsimp_lim : Tendsto (fun n => (μ n).real {ω | X n 1 ω = 0 ∧ X n 2 ω = 0}) atTop
      (𝓝 (poissonPointProb lam 2 0)) := by
    simpa only [hsimp_eq] using hB1 2 0
  have hp2_pos : 0 < poissonPointProb lam 2 0 := poissonPointProb_pos hlam 2 0
  by_cases hKne : K.Nonempty
  · have hP0_simp : P0.real {z : ℕ → ℕ | z 0 = 0 ∧ z 1 = 0} = poissonPointProb lam 2 0 := by
      have hset : {z : ℕ → ℕ | z 0 = 0 ∧ z 1 = 0} =
          {z : ℕ → ℕ | ∀ i : Fin 2, Z0 (i.1 + 1) z = (0 : Fin 2 → ℕ) i} := by
        ext z; simp [Z0, Fin.forall_fin_two]
      rw [hset]
      exact measureReal_prefix_eq_poissonPointProb (fun ℓ hℓ => (hlam ℓ hℓ).le)
        hZ0_meas hZ0_indep hZ0_law 2 0
    have hinf_cont : Continuous (fun f : HoloSpace D => compactInfNorm K (extend f)) :=
      continuous_compactInfNorm hKne hK hKD
    have hinf_pos : ∀ f : HoloSpace D,
        0 < compactInfNorm K (extend f) ↔ ∀ z ∈ K, extend f z ≠ 0 := fun f =>
      compactInfNorm_pos_iff hKne hK ((differentiableOn_extend f).continuousOn.mono hKD)
    have hP1 : Tendsto (fun n =>
        (μ n).real {ω | (∀ z ∈ K, extend (F n ω) z ≠ 0) ∧ X n 1 ω = 0 ∧ X n 2 ω = 0} /
          (μ n).real {ω | X n 1 ω = 0 ∧ X n 2 ω = 0}) atTop (𝓝 1) := by
      rw [Metric.tendsto_nhds]; intro η hη
      let E : ℕ → Set (ℕ → ℕ) := fun r =>
        {z | compactInfNorm K (extend (W z)) < 2 / ((r : ℝ) + 1) ∧ z 0 = 0 ∧ z 1 = 0}
      have hE_meas : ∀ r, MeasurableSet (E r) := fun r =>
        (measurableSet_lt (hinf_cont.measurable.comp hW_meas) measurable_const).inter
          (((measurable_pi_apply 0) (measurableSet_singleton 0)).inter
            ((measurable_pi_apply 1) (measurableSet_singleton 0)))
      have hE_lim : Tendsto (fun r => P0 (E r)) atTop (𝓝 (P0 (⋂ r, E r))) :=
        tendsto_measure_iInter_atTop (fun r => (hE_meas r).nullMeasurableSet)
          (fun _ _ hr _ hz => ⟨lt_of_lt_of_le hz.1
            (div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (by exact_mod_cast Nat.add_le_add_right hr 1)), hz.2⟩)
          ⟨0, measure_ne_top P0 _⟩
      have hInter_zero : P0 (⋂ r, E r) = 0 := by
        have hsub : (⋂ r, E r) ⊆
            {z | ¬ (z 0 = 0 ∧ z 1 = 0 → ∀ w ∈ (D : Set ℂ), extend (W z) w ≠ 0)} := by
          intro z hz hnz
          have hz0 : z 0 = 0 ∧ z 1 = 0 := (Set.mem_iInter.mp hz 0).2
          have hpos : 0 < compactInfNorm K (extend (W z)) :=
            (hinf_pos (W z)).mpr fun w hw => hnz hz0 w (hKD hw)
          obtain ⟨r, hr⟩ := exists_nat_gt (2 / compactInfNorm K (extend (W z)))
          have hlt := (Set.mem_iInter.mp hz r).1
          have : 2 / ((r : ℝ) + 1) < compactInfNorm K (extend (W z)) := by
            rw [div_lt_iff₀ (by positivity)]
            rw [div_lt_iff₀ hpos] at hr; nlinarith
          linarith
        exact measure_mono_null hsub (ae_iff.mp hW_nz)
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
      let indS : (ℕ → ℕ) → ℝ := fun z => if z 0 = 0 ∧ z 1 = 0 then (1 : ℝ) else 0
      have hindS_cont : Continuous indS := by
        change Continuous ((fun a : ℕ × ℕ => if a.1 = 0 ∧ a.2 = 0 then (1 : ℝ) else 0) ∘
          fun z : ℕ → ℕ => (z 0, z 1))
        exact continuous_of_discreteTopology.comp ((continuous_apply 0).prodMk (continuous_apply 1))
      let g_raw : HoloSpace D × (ℕ → ℕ) → ℝ :=
        fun p => indS p.2 * φ (compactInfNorm K (extend p.1))
      have hg_cont : Continuous g_raw :=
        (hindS_cont.comp continuous_snd).mul
          (hφ_cont.comp (hinf_cont.comp continuous_fst))
      have hg_01 : ∀ p, 0 ≤ g_raw p ∧ g_raw p ≤ 1 := fun p => by
        have hφ01 : 0 ≤ φ (compactInfNorm K (extend p.1)) ∧
            φ (compactInfNorm K (extend p.1)) ≤ 1 :=
          ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
        dsimp only [g_raw, indS]; split_ifs
        · simpa using hφ01
        · simp
      let g : (HoloSpace D × (ℕ → ℕ)) →ᵇ ℝ := bcfZeroOne g_raw hg_cont hg_01
      have hg_lim := hWeak g
      have hg_P0_ge : poissonPointProb lam 2 0 - P0.real (E r) ≤ ∫ z, g (W z, z) ∂P0 := by
        let G : Set (ℕ → ℕ) :=
          {z | 2 * c₀ ≤ compactInfNorm K (extend (W z)) ∧ z 0 = 0 ∧ z 1 = 0}
        have hG_meas : MeasurableSet G :=
          (measurableSet_le measurable_const (hinf_cont.measurable.comp hW_meas)).inter
            (((measurable_pi_apply 0) (measurableSet_singleton 0)).inter
              ((measurable_pi_apply 1) (measurableSet_singleton 0)))
        have hInt_g : Integrable (fun z => g (W z, z)) P0 :=
          Integrable.of_bound
            (g.continuous.measurable.comp (hW_meas.prodMk measurable_id)).aestronglyMeasurable
            ‖g‖ (ae_of_all _ fun z => g.norm_coe_le_norm _)
        have hG_le : P0.real G ≤ ∫ z, g (W z, z) ∂P0 := by
          calc P0.real G = ∫ _ in G, (1 : ℝ) ∂P0 := by
                rw [setIntegral_const, smul_eq_mul, mul_one]
            _ ≤ ∫ z in G, g (W z, z) ∂P0 :=
                setIntegral_mono_on (integrableOn_const (hs := measure_ne_top P0 _))
                  hInt_g.integrableOn hG_meas fun z hz => by
                    rw [bcfZeroOne_apply]; dsimp only [g_raw, indS, φ]
                    simp only [hz.2, and_self, ↓reduceIte, one_mul]
                    have hge1 : 1 ≤ (compactInfNorm K (extend (W z)) - c₀) / c₀ := by
                      rw [le_div_iff₀ hc₀]; linarith [hz.1]
                    rw [min_eq_left hge1, max_eq_right zero_le_one]
            _ ≤ ∫ z, g (W z, z) ∂P0 :=
                setIntegral_le_integral hInt_g (ae_of_all _ fun z => (hg_01 _).1)
        have hpart : P0.real {z : ℕ → ℕ | z 0 = 0 ∧ z 1 = 0} = P0.real G + P0.real (E r) := by
          have h2c : 2 * c₀ = 2 / ((r : ℝ) + 1) := by simp [c₀]; ring
          have hdisj : Disjoint G (E r) :=
            Set.disjoint_left.mpr fun _ h1 h2 => by linarith [h1.1, h2.1, h2c]
          have hun : G ∪ E r = {z : ℕ → ℕ | z 0 = 0 ∧ z 1 = 0} := by
            ext z; simp only [Set.mem_union, G, E, Set.mem_ofPred_eq, h2c]
            constructor
            · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
            · intro h; rcases le_or_gt (2 / ((r : ℝ) + 1)) (compactInfNorm K (extend (W z))) with
                hle | hlt
              · exact Or.inl ⟨hle, h⟩
              · exact Or.inr ⟨hlt, h⟩
          rw [← hun, measureReal_union hdisj (hE_meas r)]
        linarith [hP0_simp, hpart, hG_le]
      have hgt : 1 - η < (∫ z, g (W z, z) ∂P0) / poissonPointProb lam 2 0 := by
        rw [lt_div_iff₀ hp2_pos]; nlinarith [hr, hp2_pos, hη, hg_P0_ge]
      have hratio : Tendsto (fun n =>
          (∫ ω, g (F n ω, fun k => X n (k + 1) ω) ∂μ n) /
            (μ n).real {ω | X n 1 ω = 0 ∧ X n 2 ω = 0}) atTop
          (𝓝 ((∫ z, g (W z, z) ∂P0) / poissonPointProb lam 2 0)) :=
        hg_lim.div hsimp_lim hp2_pos.ne'
      filter_upwards [Filter.eventually_atTop.mpr ⟨n₀, fun _ h => h⟩,
        hsimp_lim.eventually (lt_mem_nhds hp2_pos),
        hratio.eventually (lt_mem_nhds hgt)] with n hn0 hsimp_pos hrat_gt
      let S : Set (Ω n) := {ω | X n 1 ω = 0 ∧ X n 2 ω = 0}
      let G : Set (Ω n) :=
        {ω | (∀ z ∈ K, extend (F n ω) z ≠ 0) ∧ X n 1 ω = 0 ∧ X n 2 ω = 0}
      have hG_eq : G = {ω | 0 < compactInfNorm K (extend (F n ω)) ∧
          X n 1 ω = 0 ∧ X n 2 ω = 0} := by
        ext ω; simp only [G, Set.mem_ofPred_eq, hinf_pos]
      have hG_meas : MeasurableSet G := by
        rw [hG_eq]
        exact (measurableSet_lt measurable_const (hinf_cont.measurable.comp (hF_meas n hn0))).inter
          (((hX_meas n hn0 1 le_rfl) (measurableSet_singleton 0)).inter
            ((hX_meas n hn0 2 (by omega)) (measurableSet_singleton 0)))
      have hX_pi_meas : Measurable (fun ω k => X n (k + 1) ω) :=
        Measurable.of_eval fun k => hX_meas n hn0 (k + 1) (Nat.succ_le_succ (Nat.zero_le _))
      have hInt_gn : Integrable (fun ω => g (F n ω, fun k => X n (k + 1) ω)) (μ n) :=
        Integrable.of_bound
          (g.continuous.measurable.comp ((hF_meas n hn0).prodMk hX_pi_meas)).aestronglyMeasurable
          ‖g‖ (ae_of_all _ fun ω => g.norm_coe_le_norm _)
      have hgn_le : ∫ ω, g (F n ω, fun k => X n (k + 1) ω) ∂μ n ≤ (μ n).real G := by
        calc ∫ ω, g (F n ω, fun k => X n (k + 1) ω) ∂μ n
            ≤ ∫ ω, G.indicator (fun _ => (1 : ℝ)) ω ∂μ n :=
              integral_mono hInt_gn ((integrable_const _).indicator hG_meas) fun ω => by
                rw [bcfZeroOne_apply]
                by_cases hω : ω ∈ G
                · rw [Set.indicator_of_mem hω]; exact (hg_01 _).2
                · rw [Set.indicator_of_notMem hω]; dsimp only [g_raw, indS, φ]
                  split_ifs with h0
                  · have hle0 : compactInfNorm K (extend (F n ω)) ≤ 0 :=
                      not_lt.mp fun hpos => hω ⟨(hinf_pos _).mp hpos, h0⟩
                    have hneg : (compactInfNorm K (extend (F n ω)) - c₀) / c₀ ≤ 0 :=
                      div_nonpos_of_nonpos_of_nonneg (by linarith) hc₀.le
                    rw [one_mul]; exact max_le le_rfl ((min_le_right _ _).trans hneg)
                  · simp
          _ = (μ n).real G := by rw [integral_indicator_const _ hG_meas, smul_eq_mul, mul_one]
      have hdiv_ge : 1 - η < (μ n).real G / (μ n).real S :=
        lt_of_lt_of_le hrat_gt (div_le_div_of_nonneg_right hgn_le hsimp_pos.le)
      have hdiv_le : (μ n).real G / (μ n).real S ≤ 1 :=
        (div_le_one hsimp_pos).mpr (measureReal_mono fun _ hω => hω.2)
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    refine ⟨hP1, ?_⟩
    have hsub1 : Tendsto (fun n =>
        1 - (μ n).real {ω | (∀ z ∈ K, extend (F n ω) z ≠ 0) ∧ X n 1 ω = 0 ∧ X n 2 ω = 0} /
          (μ n).real {ω | X n 1 ω = 0 ∧ X n 2 ω = 0}) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hP1
    refine hsub1.congr' ?_
    filter_upwards [Filter.eventually_atTop.mpr ⟨n₀, fun _ h => h⟩,
      hsimp_lim.eventually (lt_mem_nhds hp2_pos)] with n hn0 hsimp_pos
    let S : Set (Ω n) := {ω | X n 1 ω = 0 ∧ X n 2 ω = 0}
    let G : Set (Ω n) :=
      {ω | (∀ z ∈ K, extend (F n ω) z ≠ 0) ∧ X n 1 ω = 0 ∧ X n 2 ω = 0}
    let B : Set (Ω n) :=
      {ω | (∃ z ∈ K, extend (F n ω) z = 0) ∧ X n 1 ω = 0 ∧ X n 2 ω = 0}
    have hB_eq : B = {ω | compactInfNorm K (extend (F n ω)) ≤ 0 ∧
        X n 1 ω = 0 ∧ X n 2 ω = 0} := by
      ext ω; simp only [B, Set.mem_ofPred_eq, ← not_lt, hinf_pos]; push Not; rfl
    have hB_meas : MeasurableSet B := by
      rw [hB_eq]
      exact (measurableSet_le (hinf_cont.measurable.comp (hF_meas n hn0)) measurable_const).inter
        (((hX_meas n hn0 1 le_rfl) (measurableSet_singleton 0)).inter
          ((hX_meas n hn0 2 (by omega)) (measurableSet_singleton 0)))
    have hdisj : Disjoint G B := Set.disjoint_left.mpr fun _ h1 ⟨⟨z, hz, hz0⟩, _⟩ => h1.1 z hz hz0
    have hun : G ∪ B = S := by
      ext ω; simp only [Set.mem_union, G, B, S, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro h; by_cases hall : ∀ z ∈ K, extend (F n ω) z ≠ 0
        · exact Or.inl ⟨hall, h⟩
        · push Not at hall; exact Or.inr ⟨hall, h⟩
    have hpart : (μ n).real S = (μ n).real G + (μ n).real B := by
      rw [← hun, measureReal_union hdisj hB_meas]
    have hsum1 : (μ n).real G / (μ n).real S + (μ n).real B / (μ n).real S = 1 := by
      rw [← add_div, ← hpart, div_self hsimp_pos.ne']
    change 1 - (μ n).real G / (μ n).real S = (μ n).real B / (μ n).real S
    linarith
  · rw [Set.not_nonempty_iff_eq_empty.mp hKne]
    constructor
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hsimp_lim.eventually (lt_mem_nhds hp2_pos)] with n hsimp_pos
      have heq : {ω | (∀ z ∈ (∅ : Set ℂ), extend (F n ω) z ≠ 0) ∧ X n 1 ω = 0 ∧ X n 2 ω = 0} =
          {ω | X n 1 ω = 0 ∧ X n 2 ω = 0} := by ext ω; simp
      rw [heq, div_self hsimp_pos.ne']
    · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
      have heq : {ω | (∃ z ∈ (∅ : Set ℂ), extend (F n ω) z = 0) ∧ X n 1 ω = 0 ∧ X n 2 ω = 0} =
          (∅ : Set (Ω n)) := by ext ω; simp
      dsimp only; rw [heq, measureReal_empty, zero_div]

/-! ### Section 3: Theorem 3.2 — Reinforced Small Subgraph Conditioning (`thm:reinforced-ssc`) -/

/-- **Theorem 3.2 (Reinforced Small Subgraph Conditioning, `thm:reinforced-ssc`).** Let `D ⊆ ℂ`
be an open connected domain and `I ⊆ D ∩ ℝ` a nonempty open real interval. Under conditions
`(B0)`–`(B5)`, the infinite cycle-product `W` converges almost surely in `HoloSpace D`, the joint
laws `(F_n, (X_{ℓ,n})_{ℓ≥1})` converge weakly to `(W, (Z_ℓ)_{ℓ≥1})` in `HoloSpace D × (ℕ → ℕ)`
(and marginally `F_n ⇒ W` in `HoloSpace D`), and whenever `1 + δ_ℓ` is nowhere zero on `D` for all
`ℓ ≥ 3`, `F_n` is zero-free on every compact `K ⊆ D` with conditional probability tending to `1`
given `X_{1,n} = X_{2,n} = 0`. -/
theorem reinforced_small_subgraph_conditioning {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {D : Opens ℂ} (hD_conn : IsPreconnected (D : Set ℂ))
    {I : Set ℝ} (hI_open : IsOpen I) (hI_ne : I.Nonempty)
    (hI_sub : ∀ t ∈ I, (t : ℂ) ∈ (D : Set ℂ))
    {F : ∀ n, Ω n → HoloSpace D} {X : ∀ n, ℕ → Ω n → ℕ}
    {lam : ℕ → ℝ} {δ : ℕ → ℂ → ℂ} {n₀ : ℕ}
    (hlam : ∀ ℓ ≥ 1, 0 < lam ℓ)
    (hδ : ∀ ℓ ≥ 1, DifferentiableOn ℂ (δ ℓ) D)
    (hF_meas : ∀ n ≥ n₀, Measurable (F n))
    (hX_meas : ∀ n ≥ n₀, ∀ ℓ ≥ 1, Measurable (X n ℓ))
    (hF_real : ∀ t ∈ I, ∀ᶠ n in atTop, ∀ᵐ ω ∂μ n,
      (extend (F n ω) (t : ℂ)).im = 0 ∧ 0 ≤ (extend (F n ω) (t : ℂ)).re)
    (hB1 : ∀ (m : ℕ) (c : Fin m → ℕ),
      Tendsto (fun n => (μ n).real {ω | ∀ i : Fin m, X n (i.1 + 1) ω = c i})
        atTop (𝓝 (poissonPointProb lam m c)))
    (hB2 : ∀ t ∈ I, ∀ (m : ℕ) (j : Fin m → ℕ),
      (∀ᶠ n in atTop, Integrable (fun ω =>
        extend (F n ω) (t : ℂ) *
          (∏ i : Fin m, ((X n (i.1 + 1) ω).descFactorial (j i) : ℝ) : ℂ)) (μ n)) ∧
      Tendsto (fun n => ∫ ω,
        extend (F n ω) (t : ℂ) *
          (∏ i : Fin m, ((X n (i.1 + 1) ω).descFactorial (j i) : ℝ) : ℂ) ∂μ n)
        atTop (𝓝 (∏ i : Fin m, ((lam (i.1 + 1) : ℂ) * (1 + δ (i.1 + 1) (t : ℂ))) ^ j i)))
    (hB3 : ∀ K ⊆ (D : Set ℂ), IsCompact K →
      Summable (fun ℓ => lam ℓ * (compactSupNorm K (δ ℓ)) ^ 2))
    (hB4 : ∀ t ∈ I,
      (∀ᶠ n in atTop, Integrable (fun ω => ‖extend (F n ω) (t : ℂ)‖ ^ 2) (μ n)) ∧
      ∀ ε > 0, ∀ᶠ n in atTop,
        ∫ ω, ‖extend (F n ω) (t : ℂ)‖ ^ 2 ∂μ n ≤
          Real.exp (∑' k : ℕ, lam (k + 1) * ‖δ (k + 1) (t : ℂ)‖ ^ 2) + ε)
    (hB5 : ∀ K ⊆ (D : Set ℂ), IsCompact K → ∃ C : ℝ, ∀ᶠ n in atTop, ∀ z ∈ K,
      Integrable (fun ω => ‖extend (F n ω) z‖ ^ 2) (μ n) ∧
      ∫ ω, ‖extend (F n ω) z‖ ^ 2 ∂μ n ≤ C) :
    ∃ W : (ℕ → ℕ) → HoloSpace D,
      Measurable W ∧
      (∀ᵐ z ∂poissonProductMeasure lam,
        Tendsto (fun N => cycleProductPartial D lam δ hδ (fun ℓ w => w (ℓ - 1)) N z)
          atTop (𝓝 (W z))) ∧
      (∀ g : (HoloSpace D × (ℕ → ℕ)) →ᵇ ℝ,
        Tendsto (fun n => ∫ ω, g (F n ω, fun k => X n (k + 1) ω) ∂μ n) atTop
          (𝓝 (∫ z, g (W z, z) ∂poissonProductMeasure lam))) ∧
      (∀ g : HoloSpace D →ᵇ ℝ,
        Tendsto (fun n => ∫ ω, g (F n ω) ∂μ n) atTop
          (𝓝 (∫ z, g (W z) ∂poissonProductMeasure lam))) ∧
      ((∀ ℓ ≥ 3, ∀ z ∈ (D : Set ℂ), 1 + δ ℓ z ≠ 0) →
        ∀ K ⊆ (D : Set ℂ), IsCompact K →
          Tendsto (fun n =>
            (μ n).real {ω | (∀ z ∈ K, extend (F n ω) z ≠ 0) ∧ X n 1 ω = 0 ∧ X n 2 ω = 0} /
              (μ n).real {ω | X n 1 ω = 0 ∧ X n 2 ω = 0}) atTop (𝓝 1) ∧
          Tendsto (fun n =>
            (μ n).real {ω | (∃ z ∈ K, extend (F n ω) z = 0) ∧ X n 1 ω = 0 ∧ X n 2 ω = 0} /
              (μ n).real {ω | X n 1 ω = 0 ∧ X n 2 ω = 0}) atTop (𝓝 0)) := by
  classical
  have : LocallyCompactSpace D := D.isOpen.locallyCompactSpace
  let P0 : Measure (ℕ → ℕ) := poissonProductMeasure lam
  let Z0 : ℕ → (ℕ → ℕ) → ℕ := fun ℓ z => z (ℓ - 1)
  have hlam0 : ∀ ℓ ≥ 1, 0 ≤ lam ℓ := fun ℓ hℓ => (hlam ℓ hℓ).le
  have hZ0_meas : ∀ ℓ ≥ 1, Measurable (Z0 ℓ) := fun _ _ => measurable_pi_apply _
  have hZ0_indep : iIndepFun (fun k => Z0 (k + 1)) P0 := iIndepFun_poissonProductMeasure lam
  have hZ0_law : ∀ ℓ ≥ 1, HasLaw (Z0 ℓ) (poissonMeasure (Real.toNNReal (lam ℓ))) P0 :=
    fun ℓ hℓ => by
      have h1 : ℓ - 1 + 1 = ℓ := Nat.sub_add_cancel hℓ
      simpa [Z0, h1] using hasLaw_eval_poissonProductMeasure lam (ℓ - 1)
  obtain ⟨W, hW_meas, hW_lim, hW_nz⟩ := cycle_product_well_defined_and_nonvanishing D lam hlam0
    δ hδ hB3 Z0 hZ0_meas hZ0_indep hZ0_law
  -- Joint laws `ν n` of `(F_{n + n₀}, (X_{ℓ, n + n₀})_{ℓ ≥ 1})` and target law `ν₀` of `(W, Z)`.
  let φ : ∀ n, Ω n → HoloSpace D × (ℕ → ℕ) := fun n ω => (F n ω, fun k => X n (k + 1) ω)
  have hφ_meas : ∀ n ≥ n₀, Measurable (φ n) := fun n hn =>
    (hF_meas n hn).prodMk (Measurable.of_eval fun k =>
      hX_meas n hn (k + 1) (Nat.succ_le_succ (Nat.zero_le _)))
  let ν : ℕ → ProbabilityMeasure (HoloSpace D × (ℕ → ℕ)) := fun n =>
    ⟨(μ (n + n₀)).map (φ (n + n₀)),
      (Measure.isProbabilityMeasure_map_iff
        (hφ_meas (n + n₀) (Nat.le_add_left n₀ n)).aemeasurable).mpr inferInstance⟩
  let ν₀ : ProbabilityMeasure (HoloSpace D × (ℕ → ℕ)) :=
    ⟨P0.map (fun z => (W z, z)),
      (Measure.isProbabilityMeasure_map_iff
        (hW_meas.prodMk measurable_id).aemeasurable).mpr inferInstance⟩
  -- Prokhorov compactness of `closure (range ν)`.
  have hTight_joint : IsTightMeasureSet
      {m : Measure (HoloSpace D × (ℕ → ℕ)) | ∃ n ≥ n₀, m = (μ n).map (φ n)} :=
    isTightMeasureSet_prod_of_marginals hF_meas
      (fun n hn => Measurable.of_eval fun k =>
        hX_meas n hn (k + 1) (Nat.succ_le_succ (Nat.zero_le _)))
      (holomorphic_tightness hF_meas hB5)
      (isTightMeasureSet_pi_nat_of_tendsto_poisson hlam0 hX_meas hB1)
  have hComp : IsCompact (closure (Set.range ν)) := by
    refine isCompact_closure_of_isTightMeasureSet (hTight_joint.subset ?_)
    rintro m ⟨ρ, ⟨n, rfl⟩, rfl⟩
    exact ⟨n + n₀, Nat.le_add_left n₀ n, rfl⟩
  -- Uniqueness of every ultrafilter limit `ρ` of `ν` along `u ≤ atTop`.
  have hUniq : ∀ (u : Ultrafilter ℕ) (ρ : ProbabilityMeasure (HoloSpace D × (ℕ → ℕ))),
      (u : Filter ℕ) ≤ atTop → Tendsto ν u (𝓝 ρ) → ρ = ν₀ := by
    intro u ρ hu_top hu_tend
    let ρm : Measure (HoloSpace D × (ℕ → ℕ)) := ρ.toMeasure
    have : IsProbabilityMeasure ρm := ρ.prop
    have hint_lim : ∀ g : (HoloSpace D × (ℕ → ℕ)) →ᵇ ℝ,
        Tendsto (fun n => ∫ ω, g (φ (n + n₀) ω) ∂μ (n + n₀)) u
          (𝓝 (∫ p, g p ∂ρm)) := fun g => by
      have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hu_tend g
      refine h1.congr fun n => ?_
      exact integral_map (hφ_meas (n + n₀) (Nat.le_add_left n₀ n)).aemeasurable
        g.continuous.aestronglyMeasurable
    -- Step A: The `ℕ → ℕ` marginal of `ρ` equals `P0`.
    have : IsProbabilityMeasure (ρm.map Prod.snd) :=
      (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
    have hρ_snd : ρm.map Prod.snd = P0 := by
      refine eq_poissonProductMeasure_of_forall_prefix hlam0 fun m c => ?_
      let g : (HoloSpace D × (ℕ → ℕ)) →ᵇ ℝ := bcfPrefixInd m c
      have hg_u := hint_lim g
      have hLHS_eq : ∀ n, ∫ ω, g (φ (n + n₀) ω) ∂μ (n + n₀) =
          (μ (n + n₀)).real {ω | ∀ i : Fin m, X (n + n₀) (i.1 + 1) ω = c i} := fun n => by
        let S : Set (Ω (n + n₀)) := {ω | ∀ i : Fin m, X (n + n₀) (i.1 + 1) ω = c i}
        have hS_meas : MeasurableSet S := by
          have hXm : Measurable (fun ω (i : Fin m) => X (n + n₀) (i.1 + 1) ω) :=
            Measurable.of_eval fun i => hX_meas (n + n₀) (Nat.le_add_left n₀ n) (i.1 + 1)
              (Nat.succ_le_succ (Nat.zero_le _))
          rw [show S = (fun ω (i : Fin m) => X (n + n₀) (i.1 + 1) ω) ⁻¹' {c} by
            ext ω; simp [S, funext_iff]]
          exact hXm (measurableSet_singleton c)
        have hfun : (fun ω => g (φ (n + n₀) ω)) = S.indicator (fun _ => (1 : ℝ)) := by
          funext ω
          by_cases hω : ω ∈ S
          · rw [Set.indicator_of_mem hω]
            simp [g, bcfPrefixInd, bcfZeroOne_apply, φ, funext hω]
          · rw [Set.indicator_of_notMem hω]
            have hne : (fun i : Fin m => X (n + n₀) (i.1 + 1) ω) ≠ c :=
              fun heq => hω fun i => congrFun heq i
            simp [g, bcfPrefixInd, bcfZeroOne_apply, φ, hne]
        rw [hfun, integral_indicator_const _ hS_meas, smul_eq_mul, mul_one]
      have hRHS_eq : ∫ p, g p ∂ρm =
          (ρm.map Prod.snd).real {z : ℕ → ℕ | ∀ i : Fin m, z i.1 = c i} := by
        let E : Set (ℕ → ℕ) := {z : ℕ → ℕ | ∀ i : Fin m, z i.1 = c i}
        have hE_meas : MeasurableSet E := by
          have hπ : Measurable (fun (z : ℕ → ℕ) (i : Fin m) => z i.1) :=
            Measurable.of_eval fun i => measurable_pi_apply i.1
          rw [show E = (fun (z : ℕ → ℕ) (i : Fin m) => z i.1) ⁻¹' {c} by
            ext z; simp [E, funext_iff]]
          exact hπ (measurableSet_singleton c)
        have hfun : (fun p : HoloSpace D × (ℕ → ℕ) => g p) =
            (Prod.snd ⁻¹' E).indicator (fun _ => (1 : ℝ)) := by
          funext p
          by_cases hp : p ∈ Prod.snd ⁻¹' E
          · rw [Set.indicator_of_mem hp]
            simp [g, bcfPrefixInd, bcfZeroOne_apply, funext hp]
          · rw [Set.indicator_of_notMem hp]
            have hne : (fun i : Fin m => p.2 i.1) ≠ c := fun heq => hp fun i => congrFun heq i
            simp [g, bcfPrefixInd, bcfZeroOne_apply, hne]
        rw [hfun, integral_indicator_const _ (measurable_snd hE_meas), smul_eq_mul, mul_one]
        change (ρm (Prod.snd ⁻¹' E)).toReal = ((ρm.map Prod.snd) E).toReal
        rw [Measure.map_apply measurable_snd hE_meas]
      have hB1_u : Tendsto (fun n => (μ (n + n₀)).real
          {ω | ∀ i : Fin m, X (n + n₀) (i.1 + 1) ω = c i}) u (𝓝 (poissonPointProb lam m c)) :=
        ((hB1 m c).comp (tendsto_add_atTop_nat n₀)).mono_left hu_top
      rw [← hRHS_eq]
      exact tendsto_nhds_unique (hg_u.congr hLHS_eq) hB1_u
    -- Step B & C: For every `t ∈ I`, `extend p.1 t = extend (W p.2) t` for `ρ`-a.e. `p`.
    have hpt_ae : ∀ t ∈ I, ∀ᵐ (p : HoloSpace D × (ℕ → ℕ)) ∂ρm,
        extend p.1 (t : ℂ) = extend (W p.2) (t : ℂ) := by
      intro t ht
      have hδ_im : ∀ ℓ ≥ 1, (δ ℓ (t : ℂ)).im = 0 := fun ℓ hℓ =>
        delta_im_eq_zero_of_B2 hlam hF_real hB2 ht hℓ
      -- Step B: `(extend p.1 t).im = 0` for `ρ`-a.e. `p`.
      have hp_im : ∀ᵐ p ∂ρm, (extend p.1 (t : ℂ)).im = 0 := by
        let gim : (HoloSpace D × (ℕ → ℕ)) →ᵇ ℝ :=
          bcfZeroOne (fun p => min 1 |(extend p.1 (t : ℂ)).im|)
            (continuous_const.min
              ((Complex.continuous_im.comp ((continuous_extend_eval_holo D (t : ℂ)).comp
                continuous_fst)).abs))
            (fun p => ⟨le_min zero_le_one (abs_nonneg _), min_le_left _ _⟩)
        have hev0 : ∀ᶠ n in atTop, ∫ ω, gim (φ (n + n₀) ω) ∂μ (n + n₀) = 0 := by
          filter_upwards [(tendsto_add_atTop_nat n₀).eventually (hF_real t ht)] with n hreal
          have hae : (fun ω => gim (φ (n + n₀) ω)) =ᵐ[μ (n + n₀)] fun _ => (0 : ℝ) :=
            hreal.mono fun ω hω => by simp [gim, bcfZeroOne_apply, φ, hω.1]
          rw [integral_congr_ae hae, integral_zero]
        have hzero : ∫ p, gim p ∂ρm = 0 :=
          tendsto_nhds_unique (hint_lim gim)
            ((tendsto_const_nhds.congr' (hev0.mono fun _ h => h.symm)).mono_left hu_top)
        have hInt : Integrable (fun p => gim p) ρm :=
          Integrable.of_bound gim.continuous.aestronglyMeasurable ‖gim‖
            (ae_of_all _ fun p => gim.norm_coe_le_norm p)
        have hae0 := (integral_eq_zero_iff_of_nonneg (fun p =>
          le_min zero_le_one (abs_nonneg _)) hInt).mp hzero
        exact hae0.mono fun p hp => by
          have hmin : min (1 : ℝ) |(extend p.1 (t : ℂ)).im| = 0 := hp
          rcases min_cases (1 : ℝ) |(extend p.1 (t : ℂ)).im| with ⟨h1, _⟩ | ⟨h2, _⟩
          · linarith
          · exact abs_eq_zero.mp (h2 ▸ hmin)
      -- Real partial products converge to `(extend (W z) t).re` and `(extend (W z) t).im = 0`.
      let δ_re : ℕ → ℝ := fun ℓ => (δ ℓ (t : ℂ)).re
      let F_re : ∀ n, Ω n → ℝ := fun n ω => (extend (F n ω) (t : ℂ)).re
      let W_re : (ℕ → ℕ) → ℝ := fun z => (extend (W z) (t : ℂ)).re
      have hW_re_meas : Measurable W_re :=
        Complex.continuous_re.measurable.comp
          ((continuous_extend_eval_holo D (t : ℂ)).measurable.comp hW_meas)
      have hW_re_lim : ∀ᵐ z ∂P0,
          Tendsto (fun N => realCycleProductPartial lam δ_re Z0 N z) atTop (𝓝 (W_re z)) :=
        hW_lim.mono fun z hz => by
          have h1 := (Complex.continuous_re.comp
            (continuous_extend_eval_holo D (t : ℂ))).continuousAt.tendsto.comp hz
          refine h1.congr fun N => ?_
          dsimp only [Function.comp_def]
          rw [extend_cycleProductPartial_ofReal hδ (hI_sub t ht) hδ_im N z, Complex.ofReal_re]
      have hW_im_P0 : ∀ᵐ z ∂P0, (extend (W z) (t : ℂ)).im = 0 :=
        hW_lim.mono fun z hz => by
          have h1 := (Complex.continuous_im.comp
            (continuous_extend_eval_holo D (t : ℂ))).continuousAt.tendsto.comp hz
          have h0 : ∀ N, (extend (cycleProductPartial D lam δ hδ Z0 N z) (t : ℂ)).im = 0 :=
            fun N => by
              rw [extend_cycleProductPartial_ofReal hδ (hI_sub t ht) hδ_im N z, Complex.ofReal_im]
          exact tendsto_nhds_unique (h1.congr h0) tendsto_const_nhds
      have hW_im_ρ : ∀ᵐ p ∂ρm, (extend (W p.2) (t : ℂ)).im = 0 :=
        ae_comp_of_map_eq measurable_snd hρ_snd hW_im_P0
      -- Step C: Apply Janson's real-line SSC at `t` to compare `(extend p.1 t).re` and `W_re p.2`.
      have hF_re_meas : ∀ᶠ n in atTop, Measurable (F_re n) :=
        Filter.eventually_atTop.mpr ⟨n₀, fun n hn => Complex.continuous_re.measurable.comp
          ((continuous_extend_eval_holo D (t : ℂ)).measurable.comp (hF_meas n hn))⟩
      have hF_re_nn : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ n, 0 ≤ F_re n ω :=
        (hF_real t ht).mono fun _ h => h.mono fun _ hω => hω.2
      have hX_ev_meas : ∀ᶠ n in atTop, ∀ ℓ ≥ 1, Measurable (X n ℓ) :=
        Filter.eventually_atTop.mpr ⟨n₀, fun n hn => hX_meas n hn⟩
      have hB2_re : ∀ (m : ℕ) (j : Fin m → ℕ),
          (∀ᶠ n in atTop, Integrable (fun ω =>
            F_re n ω * ∏ i : Fin m, ((X n (i.1 + 1) ω).descFactorial (j i) : ℝ)) (μ n)) ∧
          Tendsto (fun n => ∫ ω,
            F_re n ω * ∏ i : Fin m, ((X n (i.1 + 1) ω).descFactorial (j i) : ℝ) ∂μ n)
            atTop (𝓝 (∏ i : Fin m, (lam (i.1 + 1) * (1 + δ_re (i.1 + 1))) ^ j i)) := by
        intro m j
        have hprod_re : (∏ i : Fin m,
            ((lam (i.1 + 1) : ℂ) * (1 + δ (i.1 + 1) (t : ℂ))) ^ j i).re =
            ∏ i : Fin m, (lam (i.1 + 1) * (1 + δ_re (i.1 + 1))) ^ j i := by
          have heq : ∏ i : Fin m, ((lam (i.1 + 1) : ℂ) * (1 + δ (i.1 + 1) (t : ℂ))) ^ j i =
              ((∏ i : Fin m, (lam (i.1 + 1) * (1 + δ_re (i.1 + 1))) ^ j i : ℝ) : ℂ) := by
            rw [Complex.ofReal_prod]
            refine Finset.prod_congr rfl fun i _ => ?_
            have hδeq : δ (i.1 + 1) (t : ℂ) = (δ_re (i.1 + 1) : ℂ) :=
              Complex.ext rfl (hδ_im (i.1 + 1) (Nat.succ_le_succ (Nat.zero_le _)))
            rw [hδeq]; push_cast; rfl
          rw [heq, Complex.ofReal_re]
        have hae_eq : ∀ n, (∀ᵐ ω ∂μ n,
            (extend (F n ω) (t : ℂ)).im = 0 ∧ 0 ≤ (extend (F n ω) (t : ℂ)).re) →
            (fun ω => Complex.reCLM (extend (F n ω) (t : ℂ) *
              (∏ i : Fin m, ((X n (i.1 + 1) ω).descFactorial (j i) : ℝ) : ℂ))) =ᵐ[μ n]
            fun ω => F_re n ω * ∏ i : Fin m, ((X n (i.1 + 1) ω).descFactorial (j i) : ℝ) :=
          fun n hreal => hreal.mono fun ω hω => by
            dsimp only [F_re]
            rw [Complex.reCLM_apply, ← Complex.ofReal_prod, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, mul_zero, sub_zero]
        refine ⟨?_, ?_⟩
        · filter_upwards [(hB2 t ht m j).1, hF_real t ht] with n hint hreal
          exact (Complex.reCLM.integrable_comp hint).congr (hae_eq n hreal)
        · have hlim := Complex.continuous_re.continuousAt.tendsto.comp (hB2 t ht m j).2
          rw [hprod_re] at hlim
          refine hlim.congr' ?_
          filter_upwards [(hB2 t ht m j).1, hF_real t ht] with n hint hreal
          dsimp only [Function.comp_def]
          rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
          exact integral_congr_ae (hae_eq n hreal)
      have hsum_re : Summable (fun k : ℕ => lam (k + 1) * δ_re (k + 1) ^ 2) := by
        have hB3_t := hB3 {(t : ℂ)} (Set.singleton_subset_iff.mpr (hI_sub t ht)) isCompact_singleton
        have hshift := (summable_nat_add_iff 1).mpr hB3_t
        refine hshift.congr fun k => ?_
        have hsup : compactSupNorm {(t : ℂ)} (δ (k + 1)) = ‖δ (k + 1) (t : ℂ)‖ := by
          simp [compactSupNorm]
        have hδeq : δ (k + 1) (t : ℂ) = (δ_re (k + 1) : ℂ) :=
          Complex.ext rfl (hδ_im (k + 1) (Nat.succ_le_succ (Nat.zero_le _)))
        rw [hsup, hδeq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hB4_re : (∀ᶠ n in atTop, Integrable (fun ω => (F_re n ω) ^ 2) (μ n)) ∧
          ∀ ε > 0, ∀ᶠ n in atTop,
            ∫ ω, (F_re n ω) ^ 2 ∂μ n ≤
              Real.exp (∑' k : ℕ, lam (k + 1) * δ_re (k + 1) ^ 2) + ε := by
        have htsum_eq : (∑' k : ℕ, lam (k + 1) * ‖δ (k + 1) (t : ℂ)‖ ^ 2) =
            ∑' k : ℕ, lam (k + 1) * δ_re (k + 1) ^ 2 :=
          tsum_congr fun k => by
            have hδeq : δ (k + 1) (t : ℂ) = (δ_re (k + 1) : ℂ) :=
              Complex.ext rfl (hδ_im (k + 1) (Nat.succ_le_succ (Nat.zero_le _)))
            rw [hδeq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have hsq_ae : ∀ n, (∀ᵐ ω ∂μ n,
            (extend (F n ω) (t : ℂ)).im = 0 ∧ 0 ≤ (extend (F n ω) (t : ℂ)).re) →
            (fun ω => ‖extend (F n ω) (t : ℂ)‖ ^ 2) =ᵐ[μ n] fun ω => (F_re n ω) ^ 2 :=
          fun n hreal => hreal.mono fun ω hω => by
            have hFeq : extend (F n ω) (t : ℂ) = (F_re n ω : ℂ) := Complex.ext rfl hω.1
            dsimp only; rw [hFeq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        refine ⟨?_, fun ε hε => ?_⟩
        · filter_upwards [(hB4 t ht).1, hF_real t ht] with n hint hreal
          exact hint.congr (hsq_ae n hreal)
        · filter_upwards [(hB4 t ht).2 ε hε, hF_real t ht] with n hle hreal
          rw [← integral_congr_ae (hsq_ae n hreal), ← htsum_eq]
          exact hle
      -- Compare `∫ min 1 |(extend p.1 t).re - W_m(p.2)| ∂ρ = ∫ min 1 |W_re z - W_m z| ∂P0`.
      have hdisc_eq : ∀ m : ℕ,
          ∫ p, min (1 : ℝ) |(extend p.1 (t : ℂ)).re -
            realCycleProductPartial lam δ_re Z0 m p.2| ∂ρm =
          ∫ z, min (1 : ℝ) |W_re z -
            realCycleProductPartial lam δ_re Z0 m z| ∂P0 := by
        intro m
        let hm : (ℝ × (Fin m → ℕ)) →ᵇ ℝ :=
          bcfZeroOne (fun q => min 1 |q.1 - cycleWeight lam δ_re m q.2|)
            (continuous_const.min
              ((continuous_fst.sub
                ((continuous_of_discreteTopology (f := cycleWeight lam δ_re m)).comp
                  continuous_snd)).abs))
            (fun q => ⟨le_min zero_le_one (abs_nonneg _), min_le_left _ _⟩)
        let ψ : HoloSpace D × (ℕ → ℕ) → ℝ × (Fin m → ℕ) :=
          fun p => ((extend p.1 (t : ℂ)).re, fun i : Fin m => p.2 i.1)
        have hψ : Continuous ψ :=
          (Complex.continuous_re.comp ((continuous_extend_eval_holo D (t : ℂ)).comp
            continuous_fst)).prodMk
            ((continuous_pi fun i : Fin m => continuous_apply i.1).comp continuous_snd)
        let gm : (HoloSpace D × (ℕ → ℕ)) →ᵇ ℝ := hm.compContinuous ⟨ψ, hψ⟩
        have hJ_u := ((janson_small_subgraph_conditioning hlam hF_re_meas hF_re_nn hX_ev_meas
          hB1 hB2_re hsum_re hB4_re hZ0_meas hZ0_indep hZ0_law hW_re_meas hW_re_lim m hm).comp
          (tendsto_add_atTop_nat n₀)).mono_left hu_top
        have hEq_int := tendsto_nhds_unique (hint_lim gm) hJ_u
        convert hEq_int using 1
        · refine integral_congr_ae (ae_of_all _ fun p => ?_)
          have hw := realCycleProductPartial_eq_cycleWeight lam δ_re Z0 m p.2
          simp [gm, hm, ψ, Z0, bcfZeroOne_apply, hw]
        · refine integral_congr_ae (ae_of_all _ fun z => ?_)
          have hw := realCycleProductPartial_eq_cycleWeight lam δ_re Z0 m z
          simp [hm, Z0, bcfZeroOne_apply, hw]
      -- Pass to `m → ∞` via Dominated Convergence on both sides.
      have hLHS_lim : Tendsto (fun m =>
          ∫ p, min (1 : ℝ) |(extend p.1 (t : ℂ)).re -
            realCycleProductPartial lam δ_re Z0 m p.2| ∂ρm) atTop
          (𝓝 (∫ p, min (1 : ℝ) |(extend p.1 (t : ℂ)).re - W_re p.2| ∂ρm)) := by
        refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
          (fun m => (continuous_const.min
            (((Complex.continuous_re.comp ((continuous_extend_eval_holo D (t : ℂ)).comp
              continuous_fst)).sub
              ((continuous_of_discreteTopology (f := cycleWeight lam δ_re m)).comp
                ((continuous_pi fun i : Fin m => continuous_apply i.1).comp
                  continuous_snd))).abs)).aestronglyMeasurable.congr
            (ae_of_all _ fun p => by
              dsimp only; rw [realCycleProductPartial_eq_cycleWeight]; rfl))
          (integrable_const (1 : ℝ))
          (fun m => ae_of_all _ fun p => by
            rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]
            exact min_le_left _ _)
          ((ae_comp_of_map_eq measurable_snd hρ_snd hW_re_lim).mono fun p hp =>
            (continuous_const.min
              ((continuous_const.sub continuous_id).abs)).continuousAt.tendsto.comp hp)
      have hRHS_lim : Tendsto (fun m =>
          ∫ z, min (1 : ℝ) |W_re z -
            realCycleProductPartial lam δ_re Z0 m z| ∂P0) atTop (𝓝 0) := by
        have h0 : ∫ _ : ℕ → ℕ, (0 : ℝ) ∂P0 = 0 := integral_zero _ _
        rw [← h0]
        refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
          (fun m => (measurable_const.min
            (continuous_abs.measurable.comp
              (hW_re_meas.sub ((measurable_of_countable (cycleWeight lam δ_re m)).comp
                (Measurable.of_eval fun i : Fin m =>
                  measurable_pi_apply i.1))))).aestronglyMeasurable.congr
            (ae_of_all _ fun z => by
              dsimp only; rw [realCycleProductPartial_eq_cycleWeight]; rfl))
          (integrable_const (1 : ℝ))
          (fun m => ae_of_all _ fun z => by
            rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]
            exact min_le_left _ _)
          (hW_re_lim.mono fun z hz => by
            have hcont : Continuous (fun x : ℝ => min (1 : ℝ) |W_re z - x|) :=
              continuous_const.min ((continuous_const.sub continuous_id).abs)
            simpa [Function.comp_def, sub_self, min_eq_right zero_le_one] using
              hcont.continuousAt.tendsto.comp hz)
      have hInt_zero :
          ∫ p, min (1 : ℝ) |(extend p.1 (t : ℂ)).re - W_re p.2| ∂ρm = 0 :=
        tendsto_nhds_unique hLHS_lim (hRHS_lim.congr fun m => (hdisc_eq m).symm)
      have hInt_re : Integrable (fun p : HoloSpace D × (ℕ → ℕ) =>
          min (1 : ℝ) |(extend p.1 (t : ℂ)).re - W_re p.2|) ρm :=
        Integrable.of_bound
          ((measurable_const.min (continuous_abs.measurable.comp
            (((Complex.continuous_re.comp
              ((continuous_extend_eval_holo D (t : ℂ)).comp continuous_fst)).measurable.sub
              (hW_re_meas.comp measurable_snd))))).aestronglyMeasurable) 1
          (ae_of_all _ fun p => by
            rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]
            exact min_le_left _ _)
      have hp_re : ∀ᵐ p ∂ρm, (extend p.1 (t : ℂ)).re = W_re p.2 :=
        ((integral_eq_zero_iff_of_nonneg (fun p => le_min zero_le_one (abs_nonneg _))
          hInt_re).mp hInt_zero).mono fun p hp => by
            have hmin : min (1 : ℝ) |(extend p.1 (t : ℂ)).re - W_re p.2| = 0 := hp
            rcases min_cases (1 : ℝ) |(extend p.1 (t : ℂ)).re - W_re p.2| with ⟨h1, _⟩ | ⟨h2, _⟩
            · linarith
            · exact sub_eq_zero.mp (abs_eq_zero.mp (h2 ▸ hmin))
      filter_upwards [hp_re, hp_im, hW_im_ρ] with p hre him1 him2
      exact Complex.ext hre (him1.trans him2.symm)
    -- Step D: Identity theorem along a sequence `tseq k → t₀` inside `I`.
    obtain ⟨t₀, ht₀⟩ := hI_ne
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hI_open t₀ ht₀
    let tseq : ℕ → ℝ := fun k => t₀ + r / ((k : ℝ) + 2)
    have htseq_mem : ∀ k : ℕ, tseq k ∈ I := fun k => hball <| by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left,
        abs_of_pos (div_pos hr (by positivity))]
      exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
    have htseq_lim : Tendsto (fun k => (tseq k : ℂ)) atTop (𝓝[≠] (t₀ : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun k => ?_⟩
      · have h0 : Tendsto (fun k : ℕ => r / ((k : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have ht0 : Tendsto tseq atTop (𝓝 t₀) := by
          simpa [tseq, add_zero] using tendsto_const_nhds.add h0
        exact Complex.continuous_ofReal.continuousAt.tendsto.comp ht0
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        intro heq
        have hre := Complex.ofReal_injective heq
        have hpos : 0 < r / ((k : ℝ) + 2) := div_pos hr (by positivity)
        linarith
    have hall_seq : ∀ᵐ (p : HoloSpace D × (ℕ → ℕ)) ∂ρm, ∀ k : ℕ,
        extend p.1 (tseq k : ℂ) = extend (W p.2) (tseq k : ℂ) :=
      ae_all_iff.mpr fun k => hpt_ae (tseq k) (htseq_mem k)
    have hp_eq : ∀ᵐ p ∂ρm, p = (W p.2, p.2) :=
      hall_seq.mono fun p hp => by
        have hfreq : ∃ᶠ z in 𝓝[≠] (t₀ : ℂ), extend p.1 z = extend (W p.2) z :=
          Filter.frequently_iff.mpr fun {U} hU => by
            obtain ⟨k, hk⟩ := (htseq_lim.eventually hU).exists
            exact ⟨(tseq k : ℂ), hk, hp k⟩
        have hEqOn : Set.EqOn (extend p.1) (extend (W p.2)) D :=
          (analyticOnNhd_extend le_rfl p.1).eqOn_of_preconnected_of_frequently_eq
            (analyticOnNhd_extend le_rfl (W p.2)) hD_conn (hI_sub t₀ ht₀) hfreq
        have hf_eq : p.1 = W p.2 := Subtype.ext <| ContinuousMap.ext fun z => by
          rw [← extend_apply p.1 z, ← extend_apply (W p.2) z, hEqOn z.2]
        exact Prod.ext hf_eq rfl
    have hρ_eq : ρm = P0.map (fun z => (W z, z)) := by
      calc ρm = ρm.map id := Measure.map_id.symm
        _ = ρm.map (fun p => (W p.2, p.2)) :=
            Measure.map_congr hp_eq
        _ = (ρm.map Prod.snd).map (fun z => (W z, z)) :=
            (Measure.map_map (hW_meas.prodMk measurable_id) measurable_snd).symm
        _ = P0.map (fun z => (W z, z)) := by rw [hρ_snd]
    exact Subtype.ext hρ_eq
  -- Conclude full weak convergence `ν n → ν₀`.
  have hν_tend : Tendsto ν atTop (𝓝 ν₀) :=
    tendsto_of_isCompact_closure_of_unique_ultrafilter hComp hUniq
  have hWeak_joint : ∀ g : (HoloSpace D × (ℕ → ℕ)) →ᵇ ℝ,
      Tendsto (fun n => ∫ ω, g (φ n ω) ∂μ n) atTop (𝓝 (∫ z, g (W z, z) ∂P0)) := fun g => by
    rw [← tendsto_add_atTop_iff_nat n₀]
    have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν_tend g
    have hRHS : ∫ p, g p ∂(ν₀ : Measure _) = ∫ z, g (W z, z) ∂P0 :=
      integral_map (hW_meas.prodMk measurable_id).aemeasurable g.continuous.aestronglyMeasurable
    rw [hRHS] at h1
    refine h1.congr fun n => ?_
    exact integral_map (hφ_meas (n + n₀) (Nat.le_add_left n₀ n)).aemeasurable
      g.continuous.aestronglyMeasurable
  have hWeak_marg : ∀ g : HoloSpace D →ᵇ ℝ,
      Tendsto (fun n => ∫ ω, g (F n ω) ∂μ n) atTop (𝓝 (∫ z, g (W z) ∂P0)) := fun g =>
    hWeak_joint (g.compContinuous ⟨Prod.fst, continuous_fst⟩)
  exact ⟨W, hW_meas, hW_lim, hWeak_joint, hWeak_marg, fun hnz K hKD hK =>
    reinforced_ssc_zero_free_of_weak hlam hF_meas hX_meas hB1 hW_meas (hW_nz hnz) hWeak_joint
      hKD hK⟩

/-- Convenience wrapper for the conditional zero-freeness conclusion of Theorem 3.2
(`thm:reinforced-ssc`), accepting eventual measurability of `F n` and `X n ℓ` directly. -/
theorem reinforced_small_subgraph_conditioning_zero_free {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {D : Opens ℂ} (hD_conn : IsPreconnected (D : Set ℂ))
    {I : Set ℝ} (hI_open : IsOpen I) (hI_ne : I.Nonempty)
    (hI_sub : ∀ t ∈ I, (t : ℂ) ∈ (D : Set ℂ))
    {F : ∀ n, Ω n → HoloSpace D} {X : ∀ n, ℕ → Ω n → ℕ}
    {lam : ℕ → ℝ} {δ : ℕ → ℂ → ℂ}
    (hlam : ∀ ℓ ≥ 1, 0 < lam ℓ)
    (hδ : ∀ ℓ ≥ 1, DifferentiableOn ℂ (δ ℓ) D)
    (hF_meas : ∀ᶠ n in atTop, Measurable (F n))
    (hX_meas : ∀ᶠ n in atTop, ∀ ℓ ≥ 1, Measurable (X n ℓ))
    (hF_real : ∀ t ∈ I, ∀ᶠ n in atTop, ∀ᵐ ω ∂μ n,
      (extend (F n ω) (t : ℂ)).im = 0 ∧ 0 ≤ (extend (F n ω) (t : ℂ)).re)
    (hB1 : ∀ (m : ℕ) (c : Fin m → ℕ),
      Tendsto (fun n => (μ n).real {ω | ∀ i : Fin m, X n (i.1 + 1) ω = c i})
        atTop (𝓝 (poissonPointProb lam m c)))
    (hB2 : ∀ t ∈ I, ∀ (m : ℕ) (j : Fin m → ℕ),
      (∀ᶠ n in atTop, Integrable (fun ω =>
        extend (F n ω) (t : ℂ) *
          (∏ i : Fin m, ((X n (i.1 + 1) ω).descFactorial (j i) : ℝ) : ℂ)) (μ n)) ∧
      Tendsto (fun n => ∫ ω,
        extend (F n ω) (t : ℂ) *
          (∏ i : Fin m, ((X n (i.1 + 1) ω).descFactorial (j i) : ℝ) : ℂ) ∂μ n)
        atTop (𝓝 (∏ i : Fin m, ((lam (i.1 + 1) : ℂ) * (1 + δ (i.1 + 1) (t : ℂ))) ^ j i)))
    (hB3 : ∀ K ⊆ (D : Set ℂ), IsCompact K →
      Summable (fun ℓ => lam ℓ * (compactSupNorm K (δ ℓ)) ^ 2))
    (hB4 : ∀ t ∈ I,
      (∀ᶠ n in atTop, Integrable (fun ω => ‖extend (F n ω) (t : ℂ)‖ ^ 2) (μ n)) ∧
      ∀ ε > 0, ∀ᶠ n in atTop,
        ∫ ω, ‖extend (F n ω) (t : ℂ)‖ ^ 2 ∂μ n ≤
          Real.exp (∑' k : ℕ, lam (k + 1) * ‖δ (k + 1) (t : ℂ)‖ ^ 2) + ε)
    (hB5 : ∀ K ⊆ (D : Set ℂ), IsCompact K → ∃ C : ℝ, ∀ᶠ n in atTop, ∀ z ∈ K,
      Integrable (fun ω => ‖extend (F n ω) z‖ ^ 2) (μ n) ∧
      ∫ ω, ‖extend (F n ω) z‖ ^ 2 ∂μ n ≤ C)
    (hnz : ∀ ℓ ≥ 3, ∀ z ∈ (D : Set ℂ), 1 + δ ℓ z ≠ 0)
    {K : Set ℂ} (hKD : K ⊆ (D : Set ℂ)) (hK : IsCompact K) :
    Tendsto (fun n =>
      (μ n).real {ω | (∀ z ∈ K, extend (F n ω) z ≠ 0) ∧ X n 1 ω = 0 ∧ X n 2 ω = 0} /
        (μ n).real {ω | X n 1 ω = 0 ∧ X n 2 ω = 0}) atTop (𝓝 1) ∧
    Tendsto (fun n =>
      (μ n).real {ω | (∃ z ∈ K, extend (F n ω) z = 0) ∧ X n 1 ω = 0 ∧ X n 2 ω = 0} /
        (μ n).real {ω | X n 1 ω = 0 ∧ X n 2 ω = 0}) atTop (𝓝 0) := by
  obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.mp hF_meas
  obtain ⟨n₂, hn₂⟩ := Filter.eventually_atTop.mp hX_meas
  obtain ⟨_, _, _, _, _, hzf⟩ := reinforced_small_subgraph_conditioning hD_conn hI_open hI_ne
    hI_sub hlam hδ (n₀ := max n₁ n₂) (fun n hn => hn₁ n ((le_max_left n₁ n₂).trans hn))
    (fun n hn => hn₂ n ((le_max_right n₁ n₂).trans hn)) hF_real hB1 hB2 hB3 hB4 hB5
  exact hzf hnz K hKD hK

end Papers.arxiv_2610_40510
