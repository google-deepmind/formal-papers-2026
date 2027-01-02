/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.ExplicitScoreVariance
public import Papers.arxiv_2612_50207.DysonDerivative
import Mathlib.Tactic

/-! # The fitted-score variances in the kernel of the edge stability matrix -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix

/-- At and below the detection threshold, the two explicit score variances give
a null vector of the Dyson stability matrix at the bulk edge. -/
theorem explicitScoreVariance_edge_kernel {g k ρ : ℝ} {z : ℝ × ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < z.1) (hy : 0 < z.2)
    (hsub : ρ^2 ≤ scalarCriticalSquaredCorrelation g k z.1 z.2 (stationaryPoint g k z)) :
    let E := candidateEdgeValues g k z
    let ax := explicitScoreVariance false g k ρ z
    let ay := explicitScoreVariance true g k ρ z
    dysonStability g k E.1 E.2.1 E.2.2 *ᵥ ![ax,ay] = 0 := by
  intro E ax ay
  let w := stationaryPoint g k z
  let t := scalarSpectral g k z.1 z.2
  let u := fun a ↦ scalarXi g z.1 a / t a
  let v := fun a ↦ scalarXi k z.2 a / t a
  let D := fun γ l : ℝ ↦ Real.sqrt ((1+γ+l)^2-4*γ+4*l*w)
  obtain ⟨hw,hstat⟩ := stationaryPoint_spec hg hk hx hy
  have he : 0 < t w := (candidateEdgeValues_spec hg hk hx hy).1.1
  have hker := (scalar_stationary_stability hg hk hx hy hw hstat).2.2.1
  change dysonStability g k E.1 E.2.1 E.2.2 *ᵥ ![deriv u w,deriv v w] = 0 at hker
  have dt := scalarSpectral_hasDerivAt hg hk hx hy hw
  rw [hstat,zero_div] at dt
  change HasDerivAt t 0 w at dt
  have trace_deriv {γ l : ℝ} (hγ : 0 < γ) (hl : 0 < l) :
      deriv (fun a ↦ scalarXi γ l a / t a) w = (1/D γ l)/t w := by
    rw [((scalarXi_hasDerivAt hγ hl hw.le).fun_div dt he.ne').deriv]
    change (1 / D γ l * t w - scalarXi γ l w * 0) / (t w)^2 = _
    field_simp [he.ne']
    ring
  have dX : deriv u w = (1/D g z.1)/t w := trace_deriv hg hx
  have dY : deriv v w = (1/D k z.2)/t w := trace_deriv hk hy
  have edgeForm (j : Bool) :
      explicitScoreVariance j g k ρ z =
        1/(2*D (if j then k else g) (if j then z.2 else z.1)) := by
    simpa only [ite_eq_right (not_lt.mpr hsub),performanceCoordinate_eq_stationary hsub] using
      explicitScoreVariance_discriminant j hg hk hx hy (ρ := ρ)
  have scale (d : ℝ) : 1/(2*d) = t w/2*((1/d)/t w) := by
    field_simp [he.ne']
  have ha : ax = t w/2*deriv u w := by rw [dX,← scale]; exact edgeForm false
  have hb : ay = t w/2*deriv v w := by rw [dY,← scale]; exact edgeForm true
  have hvec : ![ax,ay] = (t w/2) • ![deriv u w,deriv v w] := by
    funext i
    fin_cases i
    · exact ha
    · exact hb
  rw [hvec,mulVec_smul,hker,smul_zero]

/-- The two scalar kernel equations use the same squared off-diagonal trace. -/
theorem explicitScoreVariance_edge_kernel_entries {g k ρ : ℝ} {z : ℝ × ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < z.1) (hy : 0 < z.2)
    (hsub : ρ^2 ≤ scalarCriticalSquaredCorrelation g k z.1 z.2 (stationaryPoint g k z)) :
    let E := candidateEdgeValues g k z
    let F := dysonTraceMatrix E.1 E.2.1 E.2.2
    let ax := explicitScoreVariance false g k ρ z
    let ay := explicitScoreVariance true g k ρ z
    (g/E.2.1^2-(F 0 0)^2)*ax = (F 0 1)^2*ay ∧
      (k/E.2.2^2-(F 1 1)^2)*ay = (F 0 1)^2*ax := by
  intro E F ax ay
  obtain ⟨he,hu,hv,hd,hw⟩ := candidateEdgeValues_spec hg hk hx hy
  have hsym : F 1 0 = F 0 1 :=
    (hd.stability_entries hw hg hk hx hy he.1 hu hv (stationaryPoint_spec hg hk hx hy).1).2.2.1
  have hJ := explicitScoreVariance_edge_kernel hg hk hx hy hsub
  change dysonStability g k E.1 E.2.1 E.2.2 *ᵥ ![ax,ay] = 0 at hJ
  have h₀ := congrFun hJ 0
  have h₁ := congrFun hJ 1
  simp [dysonStability,mulVec,dotProduct,Fin.sum_univ_two,← sq] at h₀ h₁
  change (g/E.2.1^2-(F 0 0)^2)*ax + -((F 0 1)^2*ay) = 0 at h₀
  change -((F 1 0)^2*ax) + (k/E.2.2^2-(F 1 1)^2)*ay = 0 at h₁
  rw [hsym] at h₁
  constructor <;> linarith only [h₀,h₁]

end Papers.arxiv_2612_50207.SphericalDesign
