/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CompactSchurBranchIdentity
public import Papers.arxiv_2612_50207.DysonConditionalEdge
import Mathlib.Tactic

/-! # Lemma A.3. Analytic edge coordinates -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix Filter Set
open scoped Topology ContDiff MatrixOrder

local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ
local notation "Pair" => ℝ × ℝ
local notation "Param" => (ℝ × ℝ) × ℝ

/-- At a positive signed coordinate the analytic traces and matrices are the ones
on the exterior Dyson branch. The exterior inverse is only used strictly above the edge. -/
theorem signed_edge_eq_exterior {g k : ℝ} {p : Pair} {h : ℝ} (ρ : ℝ)
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2) (hh : 0 < h) :
    let t := (candidateEdgeValues g k p).1 + h^2
    let uv := exteriorTracePair g k p.1 p.2 t
    displacedTraces g k p (signedEdgeDisplacement g k (p,h)) = uv ∧
      signedBulkMatrix g k (p,h) = dysonTraceMatrix t uv.1 uv.2 ∧
      signedSchurMatrix g k ρ (p,h) = outlierSignalSchur g k p.1 p.2 ρ t := by
  intro t uv
  have ht : (candidateEdgeValues g k p).1 < t := lt_add_of_pos_right _ (sq_pos_of_pos hh)
  have traces : displacedTraces g k p (signedEdgeDisplacement g k (p,h)) = uv := by
    dsimp only [uv,displacedTraces,exteriorTracePair]
    rw [← exteriorScalarInverse_eq_signed hg hk hx hy hh,
      (exteriorScalarInverse_spec hg hk hx hy ht).2]
  refine ⟨traces,?_,?_⟩
  · unfold signedBulkMatrix
    dsimp only
    rw [traces]
  · have he := exteriorSchurMatrix_eq_outlierSignalSchur ρ hg hk hx hy ht
    simpa only [exteriorSchurMatrix,t,add_sub_cancel_left,Real.sqrt_sq hh.le] using he

open scoped Matrix.Norms.L2Operator in
/-- The derivative at e+x exists, has bounded operator-norm error after subtraction
of Aρ/(2√x), and is bounded below in the Löwner order. -/
def PhysicalSchurDerivativeEstimate (g k ρ : ℝ) (p : Pair) (x c M : ℝ) : Prop :=
  let S := outlierSignalSchur g k p.1 p.2 ρ
  let t := (candidateEdgeValues g k p).1 + x
  let d := deriv S t
  HasDerivAt S d t ∧ ‖d - (1/(2*Real.sqrt x)) • boundarySchurCoefficient g k ρ p‖ ≤ M ∧
    (c/Real.sqrt x) • (1 : Two) ≤ d

open scoped Matrix.Norms.L2Operator in
private theorem physical_derivative_estimates {g k ρ : ℝ} {K : Set Pair}
    (hg : 0 < g) (hk : 0 < k) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hK : IsCompact K)
    (hp : K ⊆ Ioi 0 ×ˢ Ioi 0) :
    ∃ H c M : ℝ, 0 < H ∧ 0 < c ∧ 0 ≤ M ∧ ∀ p ∈ K, ∀ x ∈ Ioo 0 (H^2),
      PhysicalSchurDerivativeEstimate g k ρ p x c M := by
  obtain ⟨_,H,c,M,hH,hc,hM,_,_,_,hd⟩ := compact_exterior_schur_derivative hg hk hρ hρ' hK hp
  refine ⟨H,c,M,hH,hc,hM,?_⟩
  intro p hpk x hx
  let e := (candidateEdgeValues g k p).1
  have ht : e < e+x := lt_add_of_pos_right _ hx.1
  have eq : outlierSignalSchur g k p.1 p.2 ρ =ᶠ[𝓝 (e+x)] exteriorSchurMatrix g k ρ p := by
    filter_upwards [lt_mem_nhds ht] with t ht'
    exact (exteriorSchurMatrix_eq_outlierSignalSchur ρ hg hk (hp hpk).1 (hp hpk).2 ht').symm
  obtain ⟨diff,estimate,lower⟩ := hd p hpk x hx
  have D := diff.congr_of_eventuallyEq eq
  exact ⟨D.deriv ▸ D, eq.deriv_eq.symm ▸ estimate, eq.deriv_eq.symm ▸ lower⟩

open scoped Matrix.Norms.Elementwise in
/-- The conclusions of Lemma A.3 on one neighborhood U of K and one signed interval.
Bounds on the full Fréchet derivatives control every mixed coordinate derivative. -/
structure AnalyticEdgeCoordinatesOn (g k ρ : ℝ) (K U : Set Pair) (H : ℝ)
    (X Y : Param → ℝ) (RF RS : Param → Two) : Prop where
  neighborhood : IsOpen U ∧ K ⊆ U ∧ U ⊆ Ioi 0 ×ˢ Ioi 0
  radius_pos : 0 < H
  analytic_boundary : AnalyticOnNhd ℝ (stationaryPoint g k) U ∧
    AnalyticOnNhd ℝ (candidateEdgeValues g k) U
  edge : ∀ p ∈ U, let w := stationaryPoint g k p
    let E := candidateEdgeValues g k p
    let t := scalarSpectral g k p.1 p.2
    E.1 = companionConditionalEdge g k p.1 p.2 ∧ E.1 ∈ Ioo 0 1 ∧
      0 < E.2.1 ∧ 0 < E.2.2 ∧ 0 < w ∧ deriv t w = 0 ∧ 0 < deriv (deriv t) w
  expansions : ∀ a ∈ U ×ˢ Icc (-H) H,
    SignedTraceExpansionAt g k (signedEdgeDisplacement g k) X Y a ∧
    SignedMatrixExpansionAt g k ρ RF RS a
  boundary_values : ∀ p ∈ U, let E := candidateEdgeValues g k p
    displacedTraces g k p (signedEdgeDisplacement g k (p,0)) = E.2 ∧
      signedBulkMatrix g k (p,0) = boundaryTraceMatrix g k p ∧
      signedSchurMatrix g k ρ (p,0) =
        schurFromTraces p.1 p.2 E.1 ρ (boundaryTraceMatrix g k p)
  exterior : ∀ p ∈ U, ∀ h ∈ Ioc 0 H, let t := (candidateEdgeValues g k p).1+h^2
    let uv := exteriorTracePair g k p.1 p.2 t
    displacedTraces g k p (signedEdgeDisplacement g k (p,h)) = uv ∧
      signedBulkMatrix g k (p,h) = dysonTraceMatrix t uv.1 uv.2 ∧
      signedSchurMatrix g k ρ (p,h) = outlierSignalSchur g k p.1 p.2 ρ t
  slope_floor : ∃ b > 0, ∀ p ∈ K,
    b ≤ signedTraceSlope g k g p.1 p ∧ b ≤ signedTraceSlope g k k p.2 p
  schur_floor : ∃ b > 0, ∀ p ∈ K, ∃ hA : (boundarySchurCoefficient g k ρ p).PosDef,
    ∀ i, b ≤ hA.isHermitian.eigenvalues i
  remainder_bounds : ∀ m : ℕ, ∃ M : ℝ, ∀ a ∈ K ×ˢ Icc (-H) H,
    ‖iteratedFDeriv ℝ m X a‖ ≤ M ∧ ‖iteratedFDeriv ℝ m Y a‖ ≤ M ∧
    ‖iteratedFDeriv ℝ m RF a‖ ≤ M ∧ ‖iteratedFDeriv ℝ m RS a‖ ≤ M
  exterior_derivative : ∃ c M : ℝ, 0 < c ∧ 0 ≤ M ∧ ∀ p ∈ K, ∀ x ∈ Ioo 0 (H^2),
    PhysicalSchurDerivativeEstimate g k ρ p x c M

/-- Analytic edge coordinates for positive aspect ratios, every compact set of positive
penalty pairs, and each fixed 0 ≤ ρ < 1. All four remainders use the same chart. -/
theorem analytic_edge_coordinates_on_compact {g k ρ : ℝ} {K : Set Pair}
    (hg : 0 < g) (hk : 0 < k) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hK : IsCompact K)
    (hp : K ⊆ Ioi 0 ×ˢ Ioi 0) :
    ∃ U H X Y RF RS, AnalyticEdgeCoordinatesOn g k ρ K U H X Y RF RS := by
  obtain ⟨U,H,b,X,Y,RF,RS,hU,hKU,hpos,hH,hb,hA,chart,hm⟩ :=
    compact_signed_schur_expansions hg hk hρ hρ' hK hp
  obtain ⟨D,c,M,hD,hc,hM,hd⟩ := physical_derivative_estimates hg hk hρ hρ' hK hp
  let r := min H D
  have hr : 0 < r := lt_min hH hD
  have sub : Icc (-r) r ⊆ Icc (-H) H :=
    fun _ ha ↦ ⟨(neg_le_neg (min_le_left H D)).trans ha.1,ha.2.trans (min_le_left H D)⟩
  refine ⟨U,r,X,Y,RF,RS,⟨hU,hKU,hpos⟩,hr,
    ⟨(stationaryPoint_analyticOnNhd hg hk).mono hpos,
      (candidateEdgeValues_analyticOnNhd hg hk).mono hpos⟩,?_,
    fun a ha ↦ chart a ⟨ha.1,sub ha.2⟩,?_,?_,
    compact_signed_trace_slope_lower_bound hg hk hK hp,⟨b,hb,hA⟩,?_,c,M,hc,hM,?_⟩
  · intro p hpu w E t
    obtain ⟨hx,hy⟩ := hpos hpu
    obtain ⟨hw,hstat⟩ := stationaryPoint_spec hg hk hx hy
    obtain ⟨he,hu,hv,_,_⟩ := candidateEdgeValues_spec hg hk hx hy
    refine ⟨(companionConditionalEdge_eq_candidateEdge hg hk hx hy).symm,he,hu,hv,hw,?_,
      (scalarSpectral_stationary_curvature hg hk hx hy hw hstat).2⟩
    rw [(scalarSpectral_hasDerivAt hg hk hx hy hw).deriv,hstat,zero_div]
  · intro p hpu E
    obtain ⟨hs,hmat⟩ := chart (p,0) ⟨hpu,neg_nonpos.mpr hH.le,hH.le⟩
    exact ⟨Prod.ext (by simpa using hs.trace_x) (by simpa using hs.trace_y),
      by simpa using hmat.bulk_eq, by simpa using hmat.schur_eq⟩
  · intro p hpu h hh
    exact signed_edge_eq_exterior ρ hg hk (hpos hpu).1 (hpos hpu).2 hh.1
  · intro m
    let A := K ×ˢ Icc (-r) r
    have compactA : IsCompact A := hK.prod isCompact_Icc
    have scalarBound (f : Param → ℝ) (hf : AnalyticOnNhd ℝ f A) :
        ∃ B : ℝ, ∀ a ∈ A, ‖iteratedFDeriv ℝ m f a‖ ≤ B := by
      have hc' : ContinuousOn (fun a ↦ ‖iteratedFDeriv ℝ m f a‖) A := fun a ha ↦
        (((hf a ha).contDiffAt (n := ω)).continuousAt_iteratedFDeriv
          (show (m : ℕ∞ω) ≤ ω by simp)).norm.continuousWithinAt
      obtain ⟨B,hB⟩ := compactA.bddAbove_image hc'
      exact ⟨B,fun a ha ↦ hB (mem_image_of_mem _ ha)⟩
    have onChart {a : Param} (ha : a ∈ A) := (chart a ⟨hKU ha.1,sub ha.2⟩).1
    obtain ⟨bx,hx⟩ := scalarBound X (fun _ ha ↦ (onChart ha).analytic_rx)
    obtain ⟨by',hy⟩ := scalarBound Y (fun _ ha ↦ (onChart ha).analytic_ry)
    obtain ⟨bm,hmat⟩ := hm m
    refine ⟨max (max bx by') bm,?_⟩
    intro a ha
    obtain ⟨hf,hs⟩ := hmat a ⟨ha.1,sub ha.2⟩
    exact ⟨(hx a ha).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (hy a ha).trans ((le_max_right _ _).trans (le_max_left _ _)),
      hf.trans (le_max_right _ _),hs.trans (le_max_right _ _)⟩
  · intro p hpk x hx
    exact hd p hpk x ⟨hx.1,hx.2.trans_le (pow_le_pow_left₀ hr.le (min_le_right H D) 2)⟩

end Papers.arxiv_2612_50207.SphericalDesign
