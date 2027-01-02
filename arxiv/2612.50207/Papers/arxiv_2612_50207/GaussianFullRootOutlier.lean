/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianNoiseEdgeFromGOE
public import Papers.arxiv_2612_50207.PositiveExteriorRootBound
public import Papers.arxiv_2612_50207.OutlierCoordinate
public import Papers.arxiv_2612_50207.OutlierSchurSigns
import Mathlib.Tactic

/-! # The full leading ridge root above the detection threshold -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n + 1) ⊕ Fin (q n + 1)

/-- The informative leading-root conclusion of Proposition A.2. The unique
solution of the scalar outlier equation determines a level above the noise edge.
The leading root of each full data pencil converges to this level, jointly for
known means and sample centering, with the original divisor n. -/
theorem gaussian_paired_full_root_tendsto_outlier_of_above_threshold
    (hFSW : FanSunWangGOEPolynomialConvergence) (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n)) (μ : ∀ n, EuclideanSpace ℝ (J n))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1) {ρ : ℝ} (hρ : |ρ| < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (μ n) (covariance ρ (u n) (v n))) (P n))
    {g k x y : ℝ} (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hp : Tendsto (fun n ↦ ((p n + 1 : ℕ) : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ ((q n + 1 : ℕ) : ℝ)/n) atTop (𝓝 k))
    (hsup : scalarCriticalSquaredCorrelation g k x y (stationaryPoint g k (x,y)) < ρ^2) :
    let I := Ioo 0 (stationaryPoint g k (x,y))
    let rc := scalarCriticalSquaredCorrelation g k x y
    let e := (candidateEdgeValues g k (x,y)).1
    let first := fun n : ℕ ↦ (⟨0, by simp⟩ : Fin (Fintype.card (J n)))
    let root := fun c n (ω : Ω n) ↦ selectedRidgeRoot x y (first n)
      (empiricalGram (ccaAnalysisRows (R n) (μ n) c ω))
    ∃ w ∈ I, rc w = ρ^2 ∧ (∀ v ∈ I, rc v = ρ^2 → v = w) ∧
      let s := scalarSpectral g k x y w
      e < s ∧ (∀ c, TendsToZeroInProbability P (fun n ω ↦ root c n ω - s)) ∧
        ∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c, ε ≤ |root c n ω - s|}) atTop (𝓝 0) := by
  intro I rc e first root
  obtain ⟨w, ⟨hw,hr⟩, huniq⟩ := existsUnique_outlierCoordinate hg hk hx hy hsup
  refine ⟨w, hw, hr, fun v hv hvρ ↦ huniq v ⟨hv,hvρ⟩, ?_⟩
  intro s
  obtain ⟨hes,hneg,hpos⟩ := outlier_schur_signs hg hk hx hy hw hr
  have bulkRatio {d : ℕ → ℕ} {γ : ℝ}
      (h : Tendsto (fun n ↦ ((d n + 1 : ℕ) : ℝ)/n) atTop (𝓝 γ)) :
      Tendsto (fun n ↦ (d n : ℝ)/n) atTop (𝓝 γ) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_right, sub_zero] using
      h.sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  obtain ⟨B,hB⟩ := gaussian_paired_exterior_limits_of_fanSunWang hFSW P R μ u v hu hv hρ hi hl
  have hext := hB hg hk hx hy (bulkRatio hp) (bulkRatio hq)
  have hU := fun n ↦ IsUnit.of_mul_eq_one_right _ (B.orthogonal n)
  let dim (n : ℕ) : 2 ≤ Fintype.card (J n) := by simp; omega
  have one (c : Bool) : TendsToZeroInProbability P (fun n ω ↦ root c n ω - s) := by
    intro ε hε
    -- Keep the lower test level strictly outside the bulk, even for a large ε.
    obtain ⟨a,hmax,has⟩ := exists_between (max_lt (show e < s from hes) (sub_lt_self s hε))
    obtain ⟨hea,hsa⟩ := max_lt_iff.mp hmax
    have hsb : s < s+ε := lt_add_of_pos_right _ hε
    let r n (ω : Ω n) (j : Fin (Fintype.card (J n))) := selectedRidgeRoot x y j
      (empiricalGram (ccaAnalysisRows (R n) (μ n) c ω))
    let low n := {ω : Ω n | root c n ω ≤ a ∨ a ≤ r n ω ((1 : Fin 2).castLE (dim n))}
    have lowReal : Tendsto (fun n ↦ (P n).real (low n)) atTop (𝓝 0) :=
      ((hext a hea c).2.2.root_count (hneg a hea has) hU hx hy dim).2
    have lower : Tendsto (fun n ↦ P n (low n)) atTop (𝓝 0) :=
      (ENNReal.tendsto_toReal_zero_iff (fun n ↦ measure_ne_top (P n) (low n))).mp lowReal
    have upper := (hext (s+ε) (hes.trans hsb) c).2.2.upper_tail_of_posDef
      (hpos (s+ε) hsb) hU hx hy
    have hsum := lower.add upper
    rw [zero_add] at hsum
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
    intro n
    apply (measure_mono (t := low n ∪ {ω | ∃ j, s+ε ≤ r n ω j}) ?_).trans (measure_union_le _ _)
    intro ω hω
    change ε ≤ |root c n ω - s| at hω
    rcases le_abs.mp hω with h | h
    · exact Or.inr ⟨first n, show s+ε ≤ root c n ω by linarith only [h]⟩
    · exact Or.inl (Or.inl (show root c n ω ≤ a by linarith only [h,hsa]))
  refine ⟨hes,one,?_⟩
  intro ε hε
  let bad (c : Bool) (n : ℕ) := {ω : Ω n | ε ≤ |root c n ω - s|}
  have hsum := (one false ε hε).add (one true ε hε)
  rw [zero_add] at hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
  intro n
  apply (measure_mono (t := bad false n ∪ bad true n) ?_).trans (measure_union_le _ _)
  rintro ω ⟨c,hc⟩
  cases c
  · exact Or.inl hc
  · exact Or.inr hc

end Papers.arxiv_2612_50207.SphericalDesign
