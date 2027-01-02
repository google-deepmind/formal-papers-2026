/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SecondNoiseLowerTail
public import Papers.arxiv_2612_50207.SecondRootCompression
public import Papers.arxiv_2612_50207.SecondRootUpperTail
import Mathlib.Tactic

/-! # The second sample ridge root at fixed penalties -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n + 1) ⊕ Fin (q n + 1)

/-- In the Gaussian model with one population canonical pair, the second ordered
root of the full data pencil converges to the noise edge for every fixed pair
of positive penalties. Both centering conventions share the strict lower bound
and the two-sided probability limit. Both use the original divisor n. -/
theorem gaussian_paired_secondRoot_tendsto_edge_of_fanSunWang
    (hFSW : FanSunWangGOEPolynomialConvergence) (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n)) (μ : ∀ n, EuclideanSpace ℝ (J n))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1) {ρ : ℝ} (hρ : |ρ| < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (μ n) (covariance ρ (u n) (v n))) (P n))
    {g k x y : ℝ} (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hp : Tendsto (fun n ↦ ((p n + 1 : ℕ) : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ ((q n + 1 : ℕ) : ℝ)/n) atTop (𝓝 k)) :
    let e := (candidateEdgeValues g k (x,y)).1
    let second := fun n : ℕ ↦ (⟨1, by simp; omega⟩ : Fin (Fintype.card (J n)))
    let root := fun c n (ω : Ω n) ↦ selectedRidgeRoot x y (second n)
      (empiricalGram (ccaAnalysisRows (R n) (μ n) c ω))
    (∀ η > 0, Tendsto (fun n ↦ P n {ω | ∀ c, e-η < root c n ω}) atTop (𝓝 1)) ∧
    (∀ c, TendsToZeroInProbability P (fun n ω ↦ root c n ω - e)) ∧
    ∀ η > 0, Tendsto (fun n ↦ P n {ω | ∃ c, η ≤ |root c n ω - e|}) atTop (𝓝 0) := by
  intro e second root
  have bulkRatio {d : ℕ → ℕ} {γ : ℝ}
      (h : Tendsto (fun n ↦ ((d n + 1 : ℕ) : ℝ)/n) atTop (𝓝 γ)) :
      Tendsto (fun n ↦ (d n : ℝ)/n) atTop (𝓝 γ) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_right, sub_zero] using
      h.sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  obtain ⟨B,hB⟩ := gaussian_paired_secondNoiseRoot_lower_tail_of_fanSunWang
    hFSW P R μ u v hu hv hρ hi hl
  have low (η : ℝ) (hη : 0 < η) :
      Tendsto (fun n ↦ P n {ω | ∃ c, root c n ω ≤ e-η}) atTop (𝓝 0) := by
    have noise := hB hg hk hx hy (bulkRatio hp) (bulkRatio hq) η hη
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds noise
      (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    apply measure_mono
    rintro ω ⟨c,hc⟩
    exact ⟨c, fun j hj ↦ (B.noiseRoot_le_second_full c hn ω hx hy j hj).trans hc⟩
  constructor
  · intro η hη
    let good (n : ℕ) := {ω : Ω n | ∀ c, e-η < root c n ω}
    let bad (n : ℕ) := {ω : Ω n | ∃ c, root c n ω ≤ e-η}
    have hsum (n : ℕ) : 1 ≤ P n (good n) + P n (bad n) := by
      have cover : good n ∪ bad n = univ := by
        ext ω
        simp only [good, bad, mem_union, mem_ofPred_eq, mem_univ, iff_true]
        by_cases h : ∀ c, e-η < root c n ω
        · exact Or.inl h
        · exact Or.inr (by simpa only [not_forall, not_lt] using h)
      simpa only [cover, measure_univ] using measure_union_le (μ := P n) (good n) (bad n)
    have lower := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ENNReal))) (low η hη)
      (Or.inl ENNReal.one_ne_top)
    rw [tsub_zero] at lower
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le lower tendsto_const_nhds
    · exact fun n ↦ tsub_le_iff_right.mpr (hsum n)
    · exact fun _ ↦ prob_le_one
  obtain ⟨D,hD⟩ := gaussian_paired_exterior_limits_of_fanSunWang hFSW P R μ u v hu hv hρ hi hl
  have hext := hD hg hk hx hy (bulkRatio hp) (bulkRatio hq)
  have one (c : Bool) : TendsToZeroInProbability P (fun n ω ↦ root c n ω - e) := by
    intro η hη
    let dim (n : ℕ) : 2 ≤ Fintype.card (J n) := by simp; omega
    have upper : Tendsto (fun n ↦ P n {ω | e+η ≤ root c n ω}) atTop (𝓝 0) :=
      secondRoot_upper_tail_of_exterior_schur (ρ := ρ) hg hk hx hy
        (fun t ht ↦ (hext t ht c).2.2) (fun n ↦ IsUnit.of_mul_eq_one_right _ (D.orthogonal n))
        dim (lt_add_of_pos_right e hη)
    have hsum := (low η hη).add upper
    rw [zero_add] at hsum
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
    intro n
    apply (measure_mono (t := {ω | ∃ b, root b n ω ≤ e-η} ∪ {ω | e+η ≤ root c n ω}) ?_).trans
      (measure_union_le _ _)
    intro ω hω
    change η ≤ |root c n ω - e| at hω
    rcases le_abs.mp hω with h | h
    · exact Or.inr (show e+η ≤ root c n ω by linarith only [h])
    · exact Or.inl ⟨c, show root c n ω ≤ e-η by linarith only [h]⟩
  refine ⟨one, ?_⟩
  intro η hη
  let bad (c : Bool) (n : ℕ) := {ω : Ω n | η ≤ |root c n ω - e|}
  have hsum := (one false η hη).add (one true η hη)
  rw [zero_add] at hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
  intro n
  apply (measure_mono (t := bad false n ∪ bad true n) ?_).trans (measure_union_le _ _)
  rintro ω ⟨c,hc⟩
  cases c
  · exact Or.inl hc
  · exact Or.inr hc

end Papers.arxiv_2612_50207.SphericalDesign
