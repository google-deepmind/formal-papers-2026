/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CompactSchurBranchIdentity
public import Papers.arxiv_2612_50207.SchurWeightedBoundaryIntegral
import Mathlib.Tactic

/-! # Identification of the weighted resolvent at the bulk edge -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix Filter MeasureTheory Set
open scoped Topology Matrix.Norms.Elementwise
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- The inverse formula for the weighted trace follows by solving the observation-space
Schur identity for its middle factor. The coefficient is nonsingular when t² ≠ 1. -/
theorem weightedTrace_eq_explicit {t : ℝ} {F G : Two} (ht : t^2 ≠ 1)
    (h : F = dysonCoefficient t + dysonCoefficient t * G * dysonCoefficient t) :
    G = -(dysonCoefficient t)⁻¹ + (dysonCoefficient t)⁻¹ * F * (dysonCoefficient t)⁻¹ := by
  let E := dysonCoefficient t
  have hdet : IsUnit E.det := by
    rw [isUnit_iff_ne_zero]
    simpa [E, dysonCoefficient, det_fin_two, sq, sub_ne_zero] using ht
  have h' : F-E = E*G*E := by rw [h]; abel
  have hs : E⁻¹*(F-E)*E⁻¹ = G := by
    rw [h', ← Matrix.mul_assoc E⁻¹ (E*G) E, ← Matrix.mul_assoc E⁻¹ E G,
      Matrix.nonsing_inv_mul E hdet, one_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv E hdet,
      mul_one]
  calc
    G = E⁻¹ * (F-E) * E⁻¹ := hs.symm
    _ = -E⁻¹ + E⁻¹ * F * E⁻¹ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.nonsing_inv_mul E hdet, one_mul]
      abel

/-- The exterior Dyson trace matrix has the signed chart's boundary matrix as its right limit. -/
theorem exteriorDysonTraceMatrix_tendsto_boundary {g k : ℝ} {p : ℝ × ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2) :
    let e := (candidateEdgeValues g k p).1
    Tendsto (fun t ↦ let z := exteriorTracePair g k p.1 p.2 t
      dysonTraceMatrix t z.1 z.2) (𝓝[>] e) (𝓝 (boundaryTraceMatrix g k p)) := by
  intro e
  have hp : ({p} : Set (ℝ × ℝ)) ⊆ Ioi 0 ×ˢ Ioi 0 := singleton_subset_iff.mpr ⟨hx,hy⟩
  obtain ⟨U,H,_,_,_,RF,RS,_,hpu,_,hH,_,_,hm,_⟩ :=
    compact_signed_schur_expansions hg hk (ρ := 0) le_rfl zero_lt_one isCompact_singleton hp
  have h₀ := (hm (p,0) ⟨hpu (mem_singleton p),neg_nonpos.mpr hH.le,hH.le⟩).2
  have hf₀ : signedBulkMatrix g k (p,0) = boundaryTraceMatrix g k p := by simpa using h₀.bulk_eq
  have hs : Tendsto (fun t : ℝ ↦ (p, Real.sqrt (t-e))) (𝓝[>] e) (𝓝 (p,0)) := by
    have h := (Real.continuous_sqrt.continuousAt.comp (continuousAt_id.sub continuousAt_const)
      : ContinuousAt (fun t : ℝ ↦ Real.sqrt (t-e)) e)
    simpa using (tendsto_const_nhds (x := p)).prodMk_nhds (h.tendsto.mono_left nhdsWithin_le_nhds)
  have hlim := h₀.analytic_bulk.continuousAt.tendsto.comp hs
  rw [hf₀] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : e < t)
  let h := Real.sqrt (t-e)
  have hh : 0 < h := Real.sqrt_pos.mpr (sub_pos.mpr ht)
  have lev : e+h^2 = t := by rw [Real.sq_sqrt (sub_nonneg.mpr ht.le)]; ring
  have coord := exteriorScalarInverse_eq_signed hg hk hx hy hh
  change exteriorScalarInverse g k p (e+h^2) =
    stationaryPoint g k p + signedEdgeDisplacement g k (p,h) at coord
  rw [lev] at coord
  have traces : displacedTraces g k p (signedEdgeDisplacement g k (p,h)) =
      exteriorTracePair g k p.1 p.2 t := by
    unfold displacedTraces exteriorTracePair
    dsimp only
    rw [← coord,(exteriorScalarInverse_spec hg hk hx hy ht).2]
  change dysonTraceMatrix (e+h^2) _ _ = _
  rw [lev,traces]

/-- The undivided identity passes to the edge. The signed Dyson branch and the weighted
integral can be continued separately, so the argument needs no rate for either limit. -/
theorem weightedTrace_boundary_identity {g k : ℝ} {p : ℝ × ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2) (G : ℝ → Two) :
    let e := (candidateEdgeValues g k p).1
    Tendsto G (𝓝[>] e) (𝓝 (G e)) →
    (∀ t > e, let z := exteriorTracePair g k p.1 p.2 t
      dysonTraceMatrix t z.1 z.2 = dysonCoefficient t + dysonCoefficient t * G t * dysonCoefficient t) →
    boundaryTraceMatrix g k p = dysonCoefficient e + dysonCoefficient e * G e * dysonCoefficient e := by
  intro e hG hF
  have cE : Continuous dysonCoefficient := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> first | exact continuous_id | exact continuous_const
  have hE := cE.continuousAt (x := e) |>.continuousWithinAt (s := Ioi e)
  have hR := hE.tendsto.add ((hE.tendsto.mul hG).mul hE.tendsto)
  apply tendsto_nhds_unique _ hR
  apply (exteriorDysonTraceMatrix_tendsto_boundary hg hk hx hy).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact hF t ht

end Papers.arxiv_2612_50207.SphericalDesign
