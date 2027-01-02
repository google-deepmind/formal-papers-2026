/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.ThresholdExteriorSchur
public import Papers.arxiv_2612_50207.CandidateEdgeMinimum
public import Papers.arxiv_2612_50207.ExteriorScalarInverse
public import Papers.arxiv_2612_50207.SphericalPathCertificate
import Mathlib.Tactic

/-! # The exterior Schur matrix on either side of the informative root -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix Set SphericalPath

/-- For a coordinate solving the outlier equation strictly before the stationary
point, the corresponding spectral level is above the edge. Below that level the
exterior Schur determinant is negative, and above it the matrix is positive definite. -/
theorem outlier_schur_signs {g k x y ρ w : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hw : w ∈ Ioo 0 (stationaryPoint g k (x,y)))
    (hr : scalarCriticalSquaredCorrelation g k x y w = ρ^2) :
    let e := (candidateEdgeValues g k (x,y)).1
    let s := scalarSpectral g k x y w
    let M := fun (t : ℝ) ↦
      let z := exteriorTracePair g k x y t
      let b := -ρ * exteriorScalarInverse g k (x,y) t / (z.1*z.2)
      (!![g/z.1,b; b,k/z.2] : Matrix (Fin 2) (Fin 2) ℝ)
    e < s ∧ (∀ t, e < t → t < s → (M t).det < 0) ∧ ∀ t, s < t → (M t).PosDef := by
  intro e s M
  let W := exteriorScalarInverse g k (x,y)
  let r := scalarCriticalSquaredCorrelation g k x y
  have hT := exterior_strictAntiOn (p := (x,y)) hg hk hx hy
  have hR := scalarCriticalSquaredCorrelation_strictAntiOn hg hk hx hy
  obtain ⟨v,hwv,hve⟩ := exists_between hw.2
  have hv : v ∈ Ioo 0 (stationaryPoint g k (x,y)) := ⟨hw.1.trans hwv,hve⟩
  have hs : e < s :=
    (Real.le_sqrt_of_sq_le (candidateEdge_sq_le_scalarSpectralSq hg hk hx hy hv.1)).trans_lt
      (hT hw hv hwv)
  have test (t : ℝ) (ht : e < t) :
      ((M t).det < 0 ↔ r (W t) < ρ^2) ∧ (ρ^2 < r (W t) → (M t).PosDef) := by
    let z := exteriorTracePair g k x y t
    obtain ⟨hcoord,_⟩ := exteriorScalarInverse_spec hg hk hx hy ht
    obtain ⟨hu,hv',hD,hwD,hreg⟩ := exteriorTracePair_dyson_spec hg hk hx hy ht
    have hpos : 0 < t := (candidateEdgeValues_spec hg hk hx hy).1.1.trans ht
    have hrc : criticalSquaredCorrelation g k z.1 z.2 (dysonParameter t z.1 z.2) = r (W t) := by
      rw [hwD]
      exact hD.critical_eq_scalar hwD hg hk hx hy hpos hu hv' hcoord.1
    have hM : schurFromTraces x y t ρ (dysonTraceMatrix t z.1 z.2) = M t := by
      simpa only [M, hwD, z] using hD.schur_eq ρ hu.ne' hv'.ne' hreg
    have signs := hD.schur_det_sign ρ hg hk hu hv' hreg
    dsimp only at signs
    rw [hM,hrc] at signs
    refine ⟨signs.1, fun h ↦ ?_⟩
    apply symmetric_two_posDef _ _ _ (div_pos hg hu)
    simpa [M, Matrix.det_fin_two, sq] using signs.2.2.mpr h
  refine ⟨hs, ?_, ?_⟩
  · intro t ht hts
    obtain ⟨hWt,heq⟩ := exteriorScalarInverse_spec hg hk hx hy ht
    have horder : w < W t := lt_of_not_ge fun h ↦
      hts.not_ge ((hT.antitoneOn hWt hw h).trans_eq heq)
    exact (test t ht).1.mpr ((hR hw.1 hWt.1 horder).trans_eq hr)
  · intro t hst
    obtain ⟨hWt,heq⟩ := exteriorScalarInverse_spec hg hk hx hy (hs.trans hst)
    have horder : W t < w := lt_of_not_ge fun h ↦
      hst.not_ge (heq.symm.trans_le (hT.antitoneOn hw hWt h))
    exact (test t (hs.trans hst)).2 (hr ▸ hR hWt.1 hw.1 horder)

end Papers.arxiv_2612_50207.SphericalDesign
