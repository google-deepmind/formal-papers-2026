/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianSubunitTraceLimits
public import Papers.arxiv_2612_50207.NoiseEdgeDiscreteMass
public import Papers.arxiv_2612_50207.NoiseRootCountWeights
import Mathlib.Tactic

/-! # The proportion of Gaussian noise roots above the candidate edge -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix Filter Set MeasureTheory ProbabilityTheory
open scoped Topology Matrix.Norms.L2Operator

private abbrev Test := {s : ℝ // 1 < s} × {a : ℝ // 0 < a}

/-- The spectral integral of the positive part above a threshold, with the
two marginal trace weights added. Its normalization is the Gram divisor n. -/
noncomputable def bulkRootExcess {p q m : ℕ} (n : ℕ) (W : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ)
    (x y s : ℝ) : ℝ :=
  let v := fun j ↦ selectedRidgeDirection x y j (bulkGram n W)
  ∑ j, (blockSpectralWeight n Sum.inl (v j) + blockSpectralWeight n Sum.inr (v j)) *
    max (selectedRidgeRoot x y j (bulkGram n W) - s) 0

/-- Number of ordered noise roots strictly above a threshold, counting
multiplicity and divided by n. -/
noncomputable def bulkRootCountDiv {p q m : ℕ} (n : ℕ) (W : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ)
    (x y s : ℝ) : ℝ := by
  classical
  exact ((Finset.univ.filter (fun j ↦ s < selectedRidgeRoot x y j (bulkGram n W))).card : ℝ)/n

variable {p q m : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "K" n => Fin (p n) ⊕ Fin (q n)
local notation "J" n => Fin (p n + 1) ⊕ Fin (q n + 1)

/-- Convergence of the exterior traces above one identifies the candidate as
an upper bound for the support of the limiting trace mass. -/
theorem bulkRootExcess_tendsto_of_traces (P : ∀ n, Measure (Ω n))
    (W : ∀ n, Ω n → Matrix (Fin (m n)) (K n) ℝ) {g k x y : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k))
    (htr : ∀ s > 1, TendsToZeroInProbability P (fun n ω ↦
      dist (bulkResolventTraces n (W n ω) x y s) (exteriorTracePair g k x y s))) :
    let e := (candidateEdgeValues g k (x,y)).1
    TendsToZeroInProbability P (fun n ω ↦ bulkRootExcess n (W n ω) x y e) := by
  classical
  intro e
  let f := exteriorTracePair g k x y
  let m₀ := (g+1)/x + (k+1)/y
  have hf : AnalyticOnNhd ℝ (fun s ↦ (f s).1+(f s).2) (Ioi e) := by
    intro s hs
    have h := (exteriorTracePair_analyticAt hg hk hx hy hs).contDiffAt (n := ⊤)
    exact (h.fst.add h.snd).analyticAt
  let err (z : Test) (n : ℕ) (ω : Ω n) :=
    dist (bulkResolventTraces n (W n ω) x y z.1.val) (f z.1.val)
  apply tendsToZeroInProbability_of_finite_tests P _ err (fun z ↦ z.2.val / 2)
    (fun _ ↦ univ) (by simp) (fun z ↦ half_pos z.2.property) (fun z ↦ htr _ z.1.property)
  intro ε hε
  obtain ⟨U, hU⟩ := finite_noise_edge_mass_tests (M := m₀) hf hε
  refine ⟨U, ?_⟩
  filter_upwards [hp.eventually_lt_const (lt_add_one g), hq.eventually_lt_const (lt_add_one k)]
    with n hpn hqn
  intro ω _ htest
  let Z := W n ω
  let d := fun j ↦ selectedRidgeRoot x y j (bulkGram n Z)
  let v := fun j ↦ selectedRidgeDirection x y j (bulkGram n Z)
  let wx := fun j ↦ blockSpectralWeight n Sum.inl (v j)
  let wy := fun j ↦ blockSpectralWeight n Sum.inr (v j)
  let w := fun j ↦ wx j + wy j
  have hd : ∀ j, d j ∈ Icc (-1) 1 := by
    have h : BulkExterior n x y 1 0 Z := by
      intro j
      have hj := (bulkExterior_above_one n Z hx hy (show (1:ℝ) < 2 by norm_num)).2 j
      change _ + 0 ≤ 1
      linarith
    simpa only [sub_zero] using roots_mem_of_margin n Z hx hy h
  have hw (j) : 0 ≤ w j := add_nonneg (blockSpectralWeight_nonneg _ _ _) (blockSpectralWeight_nonneg _ _ _)
  obtain ⟨hm₁,hm₂⟩ := bulkSpectralWeight_total_bounds n Z hx hy
  have hm : (∑ j, w j) ≤ m₀ := by
    simp only [w, Finset.sum_add_distrib]
    apply add_le_add (hm₁.trans ?_) (hm₂.trans ?_) <;> rw [← div_div]
    · exact div_le_div_of_nonneg_right hpn.le hx.le
    · exact div_le_div_of_nonneg_right hqn.le hy.le
  have hcut := hU d w hd hw hm (by
    intro z hz
    have hr := bulkResolventTraces_spectral_sum n Z hx hy
      (fun j ↦ ((hd j).2.trans_lt z.1.property).ne')
    have h := htest z hz
    change |dist (bulkResolventTraces n Z x y z.1.val) (f z.1.val)| < _ at h
    rw [abs_of_nonneg dist_nonneg, hr, Prod.dist_eq, max_lt_iff] at h
    simp only [Real.dist_eq] at h ⊢
    simp only [w, add_div, Finset.sum_add_distrib]
    let X := ∑ j, wx j / (z.1.val-d j)
    let Y := ∑ j, wy j / (z.1.val-d j)
    change |(X+Y)-((f z.1.val).1+(f z.1.val).2)| < _
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans_lt (by linarith only [h.1,h.2]))
  change |∑ j, w j * max (d j-e) 0| < ε
  rwa [abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j) (le_max_right _ _))]

/-- Under either centering convention the number of roots above any fixed
e+η is o_P(n). Both the count and the Gram matrix use the original n. -/
theorem PairedBulkRestoration.noise_root_count_above_edge {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {T : Bool → ∀ n, Ω n → Matrix (Fin n) (J n) ℝ}
    {ρ : ℝ} (B : PairedBulkRestoration P T ρ) {g k x y : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k)) (c : Bool) {η : ℝ} (hη : 0 < η) :
    let e := (candidateEdgeValues g k (x,y)).1
    TendsToZeroInProbability P (fun n ω ↦ bulkRootCountDiv n (B.noise c n ω) x y (e+η)) := by
  intro e ε hε
  obtain ⟨M,_,hdesign⟩ := B.endpoint_design_bound hg hk hp hq c
  let U := max x y + M^2
  have hU : 0 < U := add_pos_of_pos_of_nonneg (hx.trans_le (le_max_left ..)) (sq_nonneg M)
  have hc := bulkRootExcess_tendsto_of_traces P (B.noise c) hg hk hx hy hp hq
    (fun _ hs ↦ B.trace_convergence hg hk hx hy hs hp hq c)
    (η/U*ε) (mul_pos (div_pos hη hU) hε)
  have hlim := hdesign.add hc
  rw [zero_add] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
  intro n
  refine (measure_mono (t := _ ∪ _) ?_).trans (measure_union_le _ _)
  intro ω hω
  by_cases hW : (Real.sqrt n)⁻¹ * ‖B.noise c n ω‖ ≤ M
  · right
    have hnonneg : 0 ≤ bulkRootCountDiv n (B.noise c n ω) x y (e+η) := by
      unfold bulkRootCountDiv
      positivity
    rw [Set.mem_ofPred_eq, abs_of_nonneg hnonneg] at hω
    exact ((mul_le_mul_of_nonneg_left hω (div_pos hη hU).le).trans
      (noiseRootCount_le_weighted_excess n (B.noise c n ω) hx hy hW e hη)).trans
      (le_abs_self _)
  · exact Or.inl hW

end Papers.arxiv_2612_50207.SphericalDesign
