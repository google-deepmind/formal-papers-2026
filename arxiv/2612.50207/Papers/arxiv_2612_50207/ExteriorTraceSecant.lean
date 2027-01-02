/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.BulkTraceCompactStability
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

/-! # Secants of the marginal bulk trace above the edge -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Set
open scoped Topology

/-- At fixed positive penalties, the first marginal trace has exterior secants whose
downward slope exceeds any prescribed constant. Both spectral levels are strictly
above the candidate edge. -/
theorem exists_exteriorTracePair_steep_secant {g k x y : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) (K : ℝ) :
    ∃ s t : ℝ, (candidateEdgeValues g k (x,y)).1 < s ∧ s < t ∧
      K * (t-s) < (exteriorTracePair g k x y s).1 - (exteriorTracePair g k x y t).1 := by
  let p : ℝ × ℝ := (x,y)
  let e := (candidateEdgeValues g k p).1
  let c := signedTraceSlope g k g x p
  obtain ⟨S, hS, _, _, _, hc, _, hd, _, haxis, hbranch⟩ :=
    exists_joint_signed_traces (p := p) hg hk hx hy
  let U (h : ℝ) := (displacedTraces g k p (S (p,h))).1
  have dU : HasDerivAt U (-c) 0 := hd
  have hpar : ContinuousAt (fun h : ℝ ↦ (p,h)) 0 := continuousAt_const.prodMk continuousAt_id
  have hw : 0 < stationaryPoint g k p + S (p,0) := by
    rw [haxis.self_of_nhds.1, add_zero]
    exact (stationaryPoint_spec hg hk hx hy).1
  have hpos := (continuousAt_const.add (hS.continuousAt.comp hpar)).eventually (lt_mem_nhds hw)
  have heq : ∀ᶠ h in 𝓝[>] (0 : ℝ), (exteriorTracePair g k x y (e+h^2)).1 = U h := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hpos,
      mem_nhdsWithin_of_mem_nhds (hpar.eventually hbranch)] with h hh hp hb
    have ht : e < e + h^2 := lt_add_of_pos_right _ (sq_pos_of_pos hh)
    have hv := exteriorScalarInverse_spec hg hk hx hy ht
    have he := (existsUnique_exterior_scalar hg hk hx hy ht).unique hv
      ⟨⟨hp,hb.2.2.mp hh⟩,hb.2.1⟩
    change scalarXi g x (exteriorScalarInverse g k p (e+h^2)) / (e+h^2) =
      scalarXi g x (stationaryPoint g k p + S (p,h)) /
        scalarSpectral g k x y (stationaryPoint g k p + S (p,h))
    rw [he,hb.2.1]
    rfl
  -- Adding the quadratic spectral increment leaves the signed derivative at zero unchanged.
  let F (h : ℝ) := U h + K * h^2
  have dF : HasDerivAt F (-c) 0 := by
    have dq : HasDerivAt (fun h : ℝ ↦ K * h^2) 0 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul K)
    simpa [F] using dU.fun_add dq
  have hslope := (dF.tendsto_slope.mono_left (nhdsGT_le_nhdsNE (0 : ℝ))).eventually_lt_const
    (show -c < 0 from neg_neg_of_pos hc)
  have right : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  obtain ⟨b, hb, hbEq, hbSlope⟩ := (right.and
    (heq.and hslope)).exists
  have hbF : F b < F 0 := (slope_neg_iff_of_le (show 0 ≤ b from le_of_lt hb)).mp hbSlope
  have hFnear := dF.continuousAt.eventually (lt_mem_nhds hbF)
  have interval : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Ioo 0 b := Ioo_mem_nhdsGT hb
  obtain ⟨a, ha, haEq, haF⟩ := (interval.and
    (heq.and (mem_nhdsWithin_of_mem_nhds hFnear))).exists
  refine ⟨e+a^2, e+b^2, lt_add_of_pos_right _ (sq_pos_of_pos ha.1), ?_, ?_⟩
  · have hab : a^2 < b^2 := sq_lt_sq' (by linarith [ha.1]) ha.2
    linarith
  · rw [haEq,hbEq]
    change U b + K * b^2 < U a + K * a^2 at haF
    linarith

end Papers.arxiv_2612_50207.SphericalDesign
