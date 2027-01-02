/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.ExplicitScoreVariance
public import Papers.arxiv_2612_50207.DysonDerivative
import Mathlib.Tactic

/-! # Normalization of the two score variances at the bulk edge -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

/-- Each marginal contributes one half when its edge variance is multiplied
by the marginal discriminant, expressed here through the diagonal Dyson trace. -/
theorem explicitScoreVariance_edge_marginals {g k ρ : ℝ} {z : ℝ × ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < z.1) (hy : 0 < z.2)
    (hsub : ρ^2 ≤ scalarCriticalSquaredCorrelation g k z.1 z.2 (stationaryPoint g k z)) :
    let E := candidateEdgeValues g k z
    let F := dysonTraceMatrix E.1 E.2.1 E.2.2
    let ax := explicitScoreVariance false g k ρ z
    let ay := explicitScoreVariance true g k ρ z
    1/2 = (1+g+z.1-2*E.2.1*F 0 0)*ax ∧
      1/2 = (1+k+z.2-2*E.2.2*F 1 1)*ay := by
  intro E F ax ay
  let w := stationaryPoint g k z
  let D := fun γ l : ℝ ↦ Real.sqrt ((1+γ+l)^2-4*γ+4*l*w)
  obtain ⟨ht,hu,hv,hd,hp⟩ := candidateEdgeValues_spec hg hk hx hy
  have hw : 0 < w := (stationaryPoint_spec hg hk hx hy).1
  obtain ⟨hX,hY,_⟩ := hd.stability_entries hp hg hk hx hy ht.1 hu hv hw
  change E.2.1*F 0 0 = SphericalPath.z g z.1 w at hX
  change E.2.2*F 1 1 = SphericalPath.z k z.2 w at hY
  have edgeForm (j : Bool) : explicitScoreVariance j g k ρ z =
      1/(2*D (if j then k else g) (if j then z.2 else z.1)) := by
    simpa only [ite_eq_right (not_lt.mpr hsub),performanceCoordinate_eq_stationary hsub] using
      explicitScoreVariance_discriminant j hg hk hx hy (ρ := ρ)
  have half {γ l a f α : ℝ} (hγ : 0 < γ) (hl : 0 < l)
      (hz : a*f = SphericalPath.z γ l w) (hα : α = 1/(2*D γ l)) :
      1/2 = (1+γ+l-2*a*f)*α := by
    have hp : 0 < D γ l := Real.sqrt_pos.mpr (scalar_root_spec hγ hl hw.le).1
    have hD : 1+γ+l-2*a*f = D γ l := by
      rw [mul_assoc,hz]
      unfold SphericalPath.z D
      ring
    rw [hD,hα]
    field_simp [hp.ne']
  exact ⟨half hg hx hX (edgeForm false),half hk hy hY (edgeForm true)⟩

end Papers.arxiv_2612_50207.SphericalDesign
