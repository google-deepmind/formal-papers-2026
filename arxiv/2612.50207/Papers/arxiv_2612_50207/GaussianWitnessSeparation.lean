/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PopulationSeparationWitness
public import Papers.arxiv_2612_50207.GaussianUniformFullRoot
public import Papers.arxiv_2612_50207.GaussianSecondRootEdge
public import Papers.arxiv_2612_50207.CompactRootSeparation
public import Papers.arxiv_2612_50207.CompactFitConvergence
import Mathlib.Tactic

/-! # Uniform separation under the population condition of Lemma B.2 -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology
variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n + 1) ⊕ Fin (q n + 1)

/-- The second ordered sample root converges to the noise edge, uniformly over
a compact positive penalty set and jointly over the two centering conventions. -/
theorem gaussian_paired_secondRoot_uniform_on_compacts_of_fanSunWang
    (hFSW : FanSunWangGOEPolynomialConvergence) (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n)) (μ : ∀ n, EuclideanSpace ℝ (J n))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1) {ρ : ℝ} (hρ : |ρ| < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (μ n) (covariance ρ (u n) (v n))) (P n))
    {g k : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ ((p n+1 : ℕ) : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ ((q n+1 : ℕ) : ℝ)/n) atTop (𝓝 k))
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hpos : ∀ z ∈ K, 0 < z.1 ∧ 0 < z.2) :
    let second (n : ℕ) := (⟨1, by simp; omega⟩ : Fin (Fintype.card (J n)))
    let root := fun c n (ω : Ω n) (z : ℝ × ℝ) ↦ selectedRidgeRoot z.1 z.2 (second n)
      (empiricalGram (ccaAnalysisRows (R n) (μ n) c ω))
    ∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧
      ε ≤ |root c n ω z - (candidateEdgeValues g k z).1|}) atTop (𝓝 0) := by
  intro second root
  have point (z : ℝ × ℝ) (hz : z ∈ K) := (gaussian_paired_secondRoot_tendsto_edge_of_fanSunWang
    hFSW P R μ u v hu hv hρ hi hl hg hk (hpos z hz).1 (hpos z hz).2 hp hq).2.2
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨z₀,h₀,hmin⟩ := hK.exists_isMinOn hne (continuous_fst.min continuous_snd).continuousOn
  let ℓ := min z₀.1 z₀.2
  have hℓ : 0 < ℓ := lt_min (hpos z₀ h₀).1 (hpos z₀ h₀).2
  have floor (z : ℝ × ℝ) (hz : z ∈ K) : ℓ ≤ z.1 ∧ ℓ ≤ z.2 := le_min_iff.mp (hmin hz)
  let edge := fun z ↦ (candidateEdgeValues g k z).1
  have cont : ContinuousOn edge K := fun z hz ↦
    ((candidateEdgeValues_analyticOnNhd hg hk z (hpos z hz)).continuousAt.fst).continuousWithinAt
  let fit := fun (c : Bool) n (ω : Ω n) (z : ℝ × ℝ) (w : ℝ) ↦ w = root c n ω z
  have uniform := compact_fit_tail_of_lipschitz P K hK edge cont fit (fun _ _ _ w ↦ w)
    (fun _ ↦ ∅) (inv_nonneg.mpr hℓ.le) (by simp) (fun c n ω z _ ↦ ⟨_, rfl⟩)
  have lip (c : Bool) n (ω : Ω n) (z : ℝ × ℝ) (hz : z ∈ K) (y : ℝ × ℝ) (hy : y ∈ K) :
      |root c n ω z - root c n ω y| ≤ ℓ⁻¹ * dist z y := by
    let S := empiricalGram (ccaAnalysisRows (R n) (μ n) c ω)
    have hS := empiricalGram_posSemidef (ccaAnalysisRows (R n) (μ n) c ω)
    have hzy := selectedRidgeRoot_sub_le_relative S hS (second n) hℓ (floor z hz) (floor y hy)
    have hyz := selectedRidgeRoot_sub_le_relative S hS (second n) hℓ (floor y hy) (floor z hz)
    rw [dist_comm y z] at hyz
    rw [mul_comm, ← div_eq_mul_inv]
    apply abs_le.mpr
    exact ⟨by
      change root c n ω y - root c n ω z ≤ _ at hyz
      linarith only [hyz], hzy⟩
  have estimate := uniform (fun c n ω _ z hz y hy w v hw hv ↦
    (show w = root c n ω z from hw) ▸ (show v = root c n ω y from hv) ▸ lip c n ω z hz y hy)
  simpa [fit] using estimate (fun z hz ↦ by simpa [fit] using point z hz)

/-- Lemma B.2. The witness puts the limiting signal root above the edge at every
penalty. Every strictly positive number below the attained minimum gap gives uniform
sample separation for both centerings. The witness need only exist pointwise. -/
theorem gaussian_uniform_separation_of_population_witness
    (hFSW : FanSunWangGOEPolynomialConvergence) (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n)) (μ : ∀ n, EuclideanSpace ℝ (J n))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (μ n) (covariance ρ (u n) (v n))) (P n))
    {g k : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ ((p n+1 : ℕ) : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ ((q n+1 : ℕ) : ℝ)/n) atTop (𝓝 k))
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hpos : ∀ z ∈ K, 0 < z.1 ∧ 0 < z.2)
    (hne : K.Nonempty)
    (hw : ∀ z ∈ K, ∃ w > 0, (scalarStability g k z.1 z.2 w).PosDef ∧
      scalarCriticalSquaredCorrelation g k z.1 z.2 w < ρ^2) :
    let gap := fun z ↦ fullRootLimit g k ρ z - (candidateEdgeValues g k z).1
    (∀ z ∈ K, (candidateEdgeValues g k z).1 < fullRootLimit g k ρ z) ∧
      ∃ z₀ ∈ K, IsMinOn gap K z₀ ∧ 0 < gap z₀ ∧ ∀ a ∈ Ioo 0 (gap z₀),
        Tendsto (fun n ↦ (P n).real {ω | ∀ c : Bool, uniformRidgeSeparation
          (ccaAnalysisRows (R n) (μ n) c ω) (by simp; omega) K a}) atTop (𝓝 1) := by
  intro gap
  obtain ⟨z₀,h₀,hmin,hδ⟩ := population_witness_minimum_gap hg hk hK hne hpos hw
  have lower (z) (hz : z ∈ K) : gap z₀ ≤ gap z := hmin hz
  refine ⟨fun z hz ↦ sub_pos.mp (hδ.trans_le (lower z hz)),z₀,h₀,hmin,hδ,?_⟩
  intro a ha
  let ε := (gap z₀-a)/2
  have hε : 0 < ε := half_pos (sub_pos.mpr ha.2)
  have habs : |ρ| < 1 := by rwa [abs_of_pos hρ]
  let dim (n : ℕ) : 2 ≤ Fintype.card (J n) := by simp; omega
  let root (j : Fin 2) (c : Bool) n (ω : Ω n) (z : ℝ × ℝ) :=
    selectedRidgeRoot z.1 z.2 (j.castLE (dim n)) (empiricalGram (ccaAnalysisRows (R n) (μ n) c ω))
  let s := fullRootLimit g k ρ
  let e := fun z ↦ (candidateEdgeValues g k z).1
  let B₁ n := {ω : Ω n | ∃ c z, z ∈ K ∧ ε ≤ |root 0 c n ω z - s z|}
  let B₂ n := {ω : Ω n | ∃ c z, z ∈ K ∧ ε ≤ |root 1 c n ω z - e z|}
  have p₁ : Tendsto (fun n ↦ (P n).real (B₁ n)) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff (fun n ↦ measure_ne_top (P n) (B₁ n))).mpr
      ((gaussian_paired_full_root_uniform_on_compacts_of_fanSunWang hFSW P R μ u v hu hv habs hi hl
        hg hk hp hq hK hpos).1 ε hε)
  have p₂ : Tendsto (fun n ↦ (P n).real (B₂ n)) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff (fun n ↦ measure_ne_top (P n) (B₂ n))).mpr
      (gaussian_paired_secondRoot_uniform_on_compacts_of_fanSunWang hFSW P R μ u v hu hv habs hi hl
        hg hk hp hq hK hpos ε hε)
  have prob := (tendsto_const_nhds (x := (1:ℝ))).sub (p₁.add p₂)
  simp only [zero_add,sub_zero] at prob
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le prob tendsto_const_nhds _ (fun _ ↦ measureReal_le_one)
  intro n
  let good := {ω : Ω n | ∀ c : Bool,
    uniformRidgeSeparation (ccaAnalysisRows (R n) (μ n) c ω) (dim n) K a}
  have cover : univ ⊆ good ∪ (B₁ n ∪ B₂ n) := by
    intro ω _
    by_cases bad : ω ∈ B₁ n ∪ B₂ n
    · exact Or.inr bad
    apply Or.inl
    intro c
    have hgap (z : K) : a ≤ leadingRidgeGap (dim n) z.val.1 z.val.2
        (empiricalGram (ccaAnalysisRows (R n) (μ n) c ω)) := by
      have lo := (abs_lt.mp (lt_of_not_ge fun h ↦ bad (Or.inl ⟨c,z.val,z.2,h⟩))).1
      have hi' := (abs_lt.mp (lt_of_not_ge fun h ↦ bad (Or.inr ⟨c,z.val,z.2,h⟩))).2
      change a ≤ root 0 c n ω z - root 1 c n ω z
      have hz : gap z₀ ≤ s z - e z := lower z z.2
      dsimp only [ε] at lo hi'
      linarith only [lo, hi', hz]
    let _ : Nonempty K := hne.to_subtype
    refine ⟨(half_pos ha.1).trans_le (le_ciInf fun z ↦ ?_),le_ciInf hgap⟩
    exact (div_le_div_of_nonneg_right (hgap z) (by norm_num)).trans
      (half_leadingRidgeGap_le_root _ (empiricalGram_posSemidef _) _ (hpos z z.2).1 (hpos z z.2).2)
  have bound := (measureReal_mono (μ := P n) cover).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (measureReal_union_le _ _)))
  rw [probReal_univ] at bound
  change 1 - _ ≤ (P n).real good
  linarith only [bound]

end Papers.arxiv_2612_50207.SphericalDesign
