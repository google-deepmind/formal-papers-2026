/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianLargestNoiseRoot
public import Papers.arxiv_2612_50207.SecondNoiseTraceSecant
import Mathlib.Tactic

/-! # Two noise roots near the upper edge -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "I" n => Fin (Fintype.card (Fin (p n) ⊕ Fin (q n)))

/-- Convergence of the exterior traces and an upper bound on all noise roots imply that
the probability of having at most one root above the edge minus a fixed tolerance tends
to zero. At two fixed exterior levels, a single exceptional pole has weight of order 1/n. -/
theorem secondNoiseRoot_lower_tail_of_exterior_traces
    {m : ℕ → ℕ} (P : ∀ n, Measure (Ω n))
    (W : ∀ n, Ω n → Matrix (Fin (m n)) (Fin (p n) ⊕ Fin (q n)) ℝ)
    {g k x y : ℝ} (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (htrace : ∀ s > (candidateEdgeValues g k (x,y)).1,
      TendsToZeroInProbability P (fun n ω ↦
        dist (bulkResolventTraces n (W n ω) x y s) (exteriorTracePair g k x y s)))
    (hupper : ∀ δ > 0, Tendsto (fun n ↦ P n {ω | ∃ j, (candidateEdgeValues g k (x,y)).1 + δ <
      selectedRidgeRoot x y j (bulkGram n (W n ω))}) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n ↦ P n {ω | ∀ j : I n, 1 ≤ j.val → selectedRidgeRoot x y j (bulkGram n (W n ω)) ≤
      (candidateEdgeValues g k (x,y)).1 - η}) atTop (𝓝 0) := by
  let e := (candidateEdgeValues g k (x,y)).1
  let K := ((g+1)/x)/η^2 + 1
  let z := exteriorTracePair g k x y
  obtain ⟨s,t,hs,hst,hd⟩ := exists_exteriorTracePair_steep_secant hg hk hx hy K
  let ε := ((z s).1 - (z t).1 - K*(t-s))/3
  have hε : 0 < ε := div_pos (sub_pos.mpr hd) (by norm_num)
  let Z (a : ℝ) (n : ℕ) (ω : Ω n) := bulkResolventTraces n (W n ω) x y a
  let bad (a : ℝ) (n : ℕ) := {ω : Ω n | ε ≤ |dist (Z a n ω) (z a)|}
  let δ := (s-e)/2
  let up (n : ℕ) := {ω : Ω n | ∃ j, e+δ < selectedRidgeRoot x y j (bulkGram n (W n ω))}
  have tail (a : ℝ) (ha : e < a) :
      Tendsto (fun n ↦ P n (bad a n)) atTop (𝓝 0) := htrace a ha ε hε
  have hu : Tendsto (fun n ↦ P n (up n)) atTop (𝓝 0) := hupper δ (half_pos (sub_pos.mpr hs))
  have hsum := ((tail s hs).add (tail t (hs.trans hst))).add hu
  simp only [zero_add] at hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (.of_forall fun _ ↦ zero_le) ?_
  let D := min x y*(s-e)^2
  have hD : 0 < D := mul_pos (lt_min hx hy) (sq_pos_of_pos (sub_pos.mpr hs))
  obtain ⟨N,hN⟩ := exists_nat_ge (4/D)
  filter_upwards [hp.eventually_lt_const (lt_add_one g),eventually_ge_atTop N] with n hn hnN
  have hmass : (p n : ℝ)/(n*x) ≤ (g+1)/x := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right hn.le hx.le
  have h4 : 4 ≤ (n : ℝ)*D := (div_le_iff₀ hD).mp (hN.trans (by exact_mod_cast hnN))
  have hsingle : 4/((n : ℝ)*min x y*(s-e)^2) ≤ 1 := by
    rw [mul_assoc]
    exact (div_le_one (by linarith only [h4] : 0 < (n : ℝ)*D)).mpr h4
  apply (measure_mono (t := (bad s n ∪ bad t n) ∪ up n) ?_).trans
    ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
  intro ω hlow
  by_contra h
  have hall (j) : selectedRidgeRoot x y j (bulkGram n (W n ω)) ≤ (e+s)/2 := by
    have hle : selectedRidgeRoot x y j (bulkGram n (W n ω)) ≤ e+δ :=
      le_of_not_gt fun hj ↦ h (Or.inr ⟨j,hj⟩)
    dsimp only [δ] at hle
    linarith only [hle]
  have close (a : ℝ) (ha : ω ∉ bad a n) : |(Z a n ω).1 - (z a).1| < ε := by
    have habs : |dist (Z a n ω) (z a)| < ε := lt_of_not_ge ha
    rw [abs_of_nonneg dist_nonneg, Prod.dist_eq, max_lt_iff] at habs
    simpa only [Real.dist_eq] using habs.1
  have h₁ := (abs_lt.mp (close s (fun hbad ↦ h (Or.inl (Or.inl hbad))))).1
  have h₂ := (abs_lt.mp (close t (fun hbad ↦ h (Or.inl (Or.inr hbad))))).2
  have hbd : (Z s n ω).1 - (Z t n ω).1 ≤ K*(t-s) :=
    (bulkResolventTraces_fst_secant_le_of_nonleading n (W n ω) hx hy hη hs hst hall hlow).trans
      (mul_le_mul_of_nonneg_right (add_le_add
        (div_le_div_of_nonneg_right hmass (sq_nonneg η)) hsingle) (sub_nonneg.mpr hst.le))
  dsimp only [ε] at h₁ h₂ hε
  linarith only [h₁,h₂,hbd,hε]

local notation "J" n => Fin (p n + 1) ⊕ Fin (q n + 1)

/-- At fixed positive penalties both noise designs have at least two roots strictly above
the edge minus any fixed positive tolerance, outside a joint event of vanishing probability. -/
theorem gaussian_paired_secondNoiseRoot_lower_tail_of_fanSunWang
    (hFSW : FanSunWangGOEPolynomialConvergence) (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n)) (μ : ∀ n, EuclideanSpace ℝ (J n))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1) {ρ : ℝ} (hρ : |ρ| < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (μ n) (covariance ρ (u n) (v n))) (P n)) :
    ∃ B : PairedBulkRestoration P (fun c n ↦ ccaAnalysisRows (R n) (μ n) c) ρ,
      ∀ {g k x y : ℝ}, 0 < g → 0 < k → 0 < x → 0 < y →
        Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g) →
        Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k) →
        let e := (candidateEdgeValues g k (x,y)).1
        ∀ η > 0, Tendsto (fun n ↦ P n {ω | ∃ c, ∀ j : I n, 1 ≤ j.val →
          selectedRidgeRoot x y j (bulkGram n (B.noise c n ω)) ≤ e-η}) atTop (𝓝 0) := by
  obtain ⟨B,htrace⟩ := gaussian_paired_exterior_limits_of_fanSunWang hFSW P R μ u v hu hv hρ hi hl
  refine ⟨B, ?_⟩
  intro g k x y hg hk hx hy hp hq e η hη
  let bad (c : Bool) (n : ℕ) := {ω : Ω n | ∀ j : I n, 1 ≤ j.val →
    selectedRidgeRoot x y j (bulkGram n (B.noise c n ω)) ≤ e-η}
  have lower (c : Bool) : Tendsto (fun n ↦ P n (bad c n)) atTop (𝓝 0) := by
    apply secondNoiseRoot_lower_tail_of_exterior_traces P (B.noise c) hg hk hx hy hp
      (fun s hs ↦ (htrace hg hk hx hy hp hq s hs c).1) _ hη
    intro δ hδ
    have hu := B.joint_noise_upper_edge_of_standard hg hk hx hy hp hq
      (((hFSW.ambientTranslatedLimits hg hk).shiftedPencilMoments hg hk).upperEdge hg hk hx hy) hδ
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ ↦ zero_le)
    intro n
    exact measure_mono fun ω ⟨j,hj⟩ ↦ ⟨c,j,hj⟩
  have hsum := (lower false).add (lower true)
  rw [zero_add] at hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
  intro n
  apply (measure_mono (t := bad false n ∪ bad true n) ?_).trans (measure_union_le _ _)
  rintro ω ⟨c,hc⟩
  cases c
  · exact Or.inl hc
  · exact Or.inr hc

end Papers.arxiv_2612_50207.SphericalDesign
