/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.ExteriorTraceAnalytic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! # The certified spherical comparison point on the exterior branch -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Set SphericalPath

/-- Every positive coordinate to the left of the stationary point gives a level
strictly above the edge, and the exterior inverse recovers that coordinate. -/
theorem exteriorScalarInverse_at_scalarSpectral {g k : ℝ} {p : ℝ × ℝ} {w : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2)
    (hw : w ∈ Ioo 0 (stationaryPoint g k p)) :
    let t := scalarSpectral g k p.1 p.2 w
    (candidateEdgeValues g k p).1 < t ∧ exteriorScalarInverse g k p t = w := by
  intro t
  let W := stationaryPoint g k p
  obtain ⟨a,ha,hleft,_⟩ := exists_stationary_deriv_sign hg hk hx hy
  have hWa : W = a := ha.csInf_eq
  have hanti : StrictAntiOn (scalarSpectral g k p.1 p.2) (Icc w W) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc w W)
      (fun z hz ↦ (scalarSpectral_analyticAt hg hk hx hy
        (hw.1.trans_le hz.1)).continuousAt.continuousWithinAt)
    intro z hz
    rw [interior_Icc] at hz
    have hz₀ := hw.1.trans hz.1
    rw [(scalarSpectral_hasDerivAt hg hk hx hy hz₀).deriv]
    exact div_neg_of_neg_of_pos (hleft z ⟨hz₀,hz.2.trans_eq hWa⟩)
      (mul_pos (by norm_num) (scalar_dyson_solution hg hk hx hy hz₀).1)
  have ht : (candidateEdgeValues g k p).1 < t :=
    hanti ⟨le_rfl,hw.2.le⟩ ⟨hw.2.le,le_rfl⟩ hw.2
  exact ⟨ht, (existsUnique_exterior_scalar hg hk hx hy ht).unique
    (exteriorScalarInverse_spec hg hk hx hy ht) ⟨hw,rfl⟩⟩

/-- At every penalty of the spherical path, its certified witness gives an exterior
spectral level at which the Schur determinant built from the exterior traces is negative. -/
theorem sphericalPath_exterior_witness {a : ℝ} (ha : a ∈ Icc (1/10 : ℝ) 3) :
    let p := SphericalPath.penalty a
    let t := spectralValue a (witness a)
    let z := exteriorTracePair (1/5) (3/5) p.1 p.2 t
    (candidateEdgeValues (1/5) (3/5) p).1 < t ∧
      (schurFromTraces p.1 p.2 t (4/5) (dysonTraceMatrix t z.1 z.2)).det < 0 := by
  intro p t z
  have ha' : 0 < a := by linarith only [ha.1]
  have hx : 0 < p.1 := by change 0 < a/5; positivity
  have hy : 0 < p.2 := by change 0 < 3*a/5; positivity
  have hg : (0:ℝ) < 1/5 := by norm_num
  have hk : (0:ℝ) < 3/5 := by norm_num
  let W := stationaryPoint (1/5) (3/5) p
  obtain ⟨hW,hstat⟩ := stationaryPoint_spec hg hk hx hy
  have hw := witness_regular.2 a ha
  have hbefore : witness a < W := by
    by_contra! h
    have hd := (sphericalPath_witness_stability ha).2 W hW h
    have hzero := (scalar_stationary_stability hg hk hx hy hW hstat).2.2.2.1
    dsimp only at hzero
    rw [(scalarXi_spec hg hx hW.le).2.1,(scalarXi_spec hk hy hW.le).2.1] at hzero
    exact hd.ne' hzero
  obtain ⟨ht,hinv⟩ := exteriorScalarInverse_at_scalarSpectral hg hk hx hy ⟨hw,hbefore⟩
  have hscales : z = schurScales a (witness a) := by
    change (scalarXi (1/5) p.1 (exteriorScalarInverse (1/5) (3/5) p t) / t,
      scalarXi (3/5) p.2 (exteriorScalarInverse (1/5) (3/5) p t) / t) = _
    change exteriorScalarInverse (1/5) (3/5) p t = witness a at hinv
    rw [hinv,(scalarXi_spec hg hx hw.le).2.1,(scalarXi_spec hk hy hw.le).2.1]
    rfl
  refine ⟨ht, ?_⟩
  rw [hscales]
  exact sphericalPath_witness_schur_det_neg ha

end Papers.arxiv_2612_50207.SphericalDesign
