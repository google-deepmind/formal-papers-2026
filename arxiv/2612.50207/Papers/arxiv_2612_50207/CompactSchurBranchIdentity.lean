/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CompactExteriorSchurDerivative
public import Papers.arxiv_2612_50207.GaussianSubunitSchurLimit
public import Papers.arxiv_2612_50207.OutlierSchurSimpleZero

/-! # Identification of the signal Schur matrix on the exterior branch -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

/-- The signed-coordinate construction and the exterior Dyson solution give the
same signal Schur matrix at every spectral level strictly above the bulk edge. -/
theorem exteriorSchurMatrix_eq_outlierSignalSchur {g k : ℝ} {p : ℝ × ℝ} {t : ℝ}
    (ρ : ℝ) (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2)
    (ht : (candidateEdgeValues g k p).1 < t) :
    exteriorSchurMatrix g k ρ p t = outlierSignalSchur g k p.1 p.2 ρ t := by
  let e := (candidateEdgeValues g k p).1
  let h := Real.sqrt (t-e)
  have hh : 0 < h := Real.sqrt_pos.mpr (sub_pos.mpr ht)
  have level : e+h^2 = t := by
    rw [show h^2 = t-e from Real.sq_sqrt (sub_nonneg.mpr ht.le)]
    exact add_sub_cancel _ _
  have coord := exteriorScalarInverse_eq_signed hg hk hx hy hh
  change exteriorScalarInverse g k p (e+h^2) = stationaryPoint g k p + signedEdgeDisplacement g k (p,h) at coord
  rw [level] at coord
  have traces : displacedTraces g k p (signedEdgeDisplacement g k (p,h)) =
      exteriorTracePair g k p.1 p.2 t := by
    unfold displacedTraces exteriorTracePair
    dsimp only
    rw [← coord, (exteriorScalarInverse_spec hg hk hx hy ht).2]
  change schurFromTraces p.1 p.2 (e+h^2) ρ (dysonTraceMatrix (e+h^2)
    (displacedTraces g k p (signedEdgeDisplacement g k (p,h))).1
    (displacedTraces g k p (signedEdgeDisplacement g k (p,h))).2) = _
  rw [level,traces]
  exact exteriorSchur_eq hg hk hx hy ht ρ

/-- The same identity holds simultaneously throughout any set of positive penalty
pairs for all positive offsets from the corresponding bulk edges. -/
theorem exteriorSchurMatrix_eq_on_penalty_set {g k : ℝ} {K : Set (ℝ × ℝ)}
    (ρ : ℝ) (hg : 0 < g) (hk : 0 < k) (hpos : ∀ p ∈ K, 0 < p.1 ∧ 0 < p.2) :
    ∀ p ∈ K, ∀ x > 0, let t := (candidateEdgeValues g k p).1 + x
      exteriorSchurMatrix g k ρ p t = outlierSignalSchur g k p.1 p.2 ρ t := by
  intro p hp x hx
  exact exteriorSchurMatrix_eq_outlierSignalSchur ρ hg hk (hpos p hp).1 (hpos p hp).2
    (lt_add_of_pos_right _ hx)

end Papers.arxiv_2612_50207.SphericalDesign
