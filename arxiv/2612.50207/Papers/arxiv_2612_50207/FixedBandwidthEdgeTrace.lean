/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SignedWeightedSchurExpansion
public import Papers.arxiv_2612_50207.ComplexEdgeRay
public import Papers.arxiv_2612_50207.NormalizedTraceBounds
import Mathlib.Tactic

/-! # Fixed-bandwidth trace expansion at the Gaussian bulk edge -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Asymptotics Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology Matrix.Norms.L2Operator

local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

private theorem two_matrix_isBigO_of_entries {R : ℝ → Two} {r : ℝ → ℝ} {l : Filter ℝ}
    (he : ∀ i j, (fun h ↦ R h i j) =O[l] r) : R =O[l] r := by
  choose c hc bound using fun i j ↦ isBigO_iff'.mp (he i j)
  let b := ∑ i, ∑ j, c i j
  have row_nonneg (i) : 0 ≤ ∑ j, c i j := Finset.sum_nonneg fun j _ ↦ (hc i j).le
  have hb : 0 ≤ b := Finset.sum_nonneg fun i _ ↦ row_nonneg i
  have upper (i j : Fin 2) : c i j ≤ b := by
    have row : c i j ≤ ∑ a, c i a :=
      Finset.single_le_sum (fun a _ ↦ (hc i a).le) (Finset.mem_univ j)
    exact row.trans (Finset.single_le_sum (fun a _ ↦ row_nonneg a) (Finset.mem_univ i))
  apply IsBigO.of_bound (2*b)
  filter_upwards [eventually_all.mpr (fun i ↦ eventually_all.mpr (bound i))] with h hbound
  calc ‖R h‖ ≤ 2*(b*‖r h‖) := two_opNorm_le_of_entries _ (mul_nonneg hb (norm_nonneg _))
         (fun i j ↦ (hbound i j).trans (mul_le_mul_of_nonneg_right (upper i j) (norm_nonneg _)))
       _ = _ := (mul_assoc ..).symm

/-- First-order expansion in `√(η/2)` of the actual smoothed bulk trace, in operator norm.
The same spectral measure works at the critical signal and under independence. -/
theorem canonicalBulk_fixedBandwidth_edge_trace_of_gramLimits
    (hGram : StandardGaussianFeatureGramLimits) (hEdge : FanJohnstoneGaussianLeftEdgeEstimate)
    (hLaw : FanJohnstoneGaussianAveragedEstimate) (hFSW : FanSunWangGOEPolynomialConvergence)
    (p q : ℕ → ℕ) {g k x y ρ : ℝ} (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hp : Tendsto (fun n ↦ (p n:ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n:ℝ)/n) atTop (𝓝 k))
    (μ : VectorMeasure ℝ Two) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hpos : ∀ D, MeasurableSet D → (μ D).PosSemidef)
    (htr : ∀ D, MeasurableSet D → (μ D).trace = ν.real D)
    (hw : ∀ c, HasRidgeMatrixWeakLimit (fun n ↦ canonicalBulkLaw n (p n) (q n))
      (fun n ↦ canonicalBulkGram n (p n) (q n) c) (fun _ ↦ x) (fun _ ↦ y) μ)
    (hs : fullRootLimit g k ρ (x,y) = (candidateEdgeValues g k (x,y)).1) :
    let e := (candidateEdgeValues g k (x,y)).1
    let E := dysonCoefficient e
    let B := E⁻¹ * boundaryTraceCoefficient g k (x,y) * E⁻¹
    let G₀ := fittedSchurTraceLimit g k ρ (x,y)
    let G := fun η : ℝ ↦ -(∫ᵛ z, smoothedInverseWeight η (e-z) ∂•μ)
    (fun η ↦ G η - (G₀ + Real.sqrt (η/2) • B)) =O[𝓝[>] 0] (fun η : ℝ ↦ η) := by
  intro e E B G₀ G
  obtain ⟨Z,hZ,hext,hvertical⟩ := canonicalBulk_fixedBandwidth_analyticSchur
    hGram hEdge hLaw hFSW p q hg hk hx hy hp hq μ ν hpos htr hw
  have atZero : G₀ = -E⁻¹ + E⁻¹ * boundaryTraceMatrix g k (x,y) * E⁻¹ := by
    simp only [G₀,fittedSchurTraceLimit,hs,schurTraceMatrixAt,ite_true,e,E]
  apply two_matrix_isBigO_of_entries
  intro i j
  obtain ⟨R,ha,hr⟩ := weightedSchur_signed_real_expansion (z := (x,y)) hg hk hx hy i j
  have reals : ∀ᶠ h : ℝ in 𝓝[>] 0,
      Z i j ((e+h^2 : ℝ):ℂ) = ↑(G₀ i j + h * B i j + h^2 * R h) := by
    filter_upwards [hr,self_mem_nhdsWithin] with h hr' (hh : 0 < h)
    let t := e+h^2
    have ht : e < t := lt_add_of_pos_right e (sq_pos_of_pos hh)
    have hD := (exteriorTracePair_dyson_spec hg hk hx hy ht).2.2.2.2
    have eqn := hext t ht i j
    rw [← dysonWeightedTrace_eq_neg_inverse_mul hD] at eqn
    rw [eqn,atZero]
    exact congrArg Complex.ofReal hr'
  have est := fixedBandwidth_edgeRay_of_real_remainder (hZ i j) ha reals
  apply est.congr' _ .rfl
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  rw [hvertical e η hη i j]
  rfl

end Papers.arxiv_2612_50207.SphericalDesign
