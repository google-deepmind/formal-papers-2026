/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.JointSignedEdgeInverse
public import Papers.arxiv_2612_50207.SignedTraceExpansion
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! # The two bulk traces in the joint signed edge coordinate -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Set
open scoped Topology ContDiff

/-- The two marginal traces at a displacement from the stationary point. -/
noncomputable def displacedTraces (g k : ℝ) (p : ℝ × ℝ) (s : ℝ) : ℝ × ℝ :=
  let w := stationaryPoint g k p + s
  let t := scalarSpectral g k p.1 p.2 w
  (scalarXi g p.1 w / t, scalarXi k p.2 w / t)

/-- Absolute value of the signed-coordinate derivative for a view with aspect
ratio γ and penalty l. Both views use the same curvature factor. -/
noncomputable def signedTraceSlope (g k γ l : ℝ) (p : ℝ × ℝ) : ℝ :=
  1 / ((candidateEdgeValues g k p).1 *
    Real.sqrt ((1+γ+l)^2-4*γ+4*l*stationaryPoint g k p) *
    Real.sqrt (edgeQuadraticFactor g k (p,0)))

/-- Both traces are jointly analytic in the two penalties and the signed
coordinate. The two partial derivatives use one and the same local inverse. -/
theorem exists_joint_signed_traces {g k : ℝ} {p : ℝ × ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2) :
    let H := signedEdgeCoordinate g k
    let W := stationaryPoint g k
    let cx := fun l : ℝ × ℝ ↦ signedTraceSlope g k g l.1 l
    let cy := fun l : ℝ × ℝ ↦ signedTraceSlope g k k l.2 l
    ∃ S : (ℝ × ℝ) × ℝ → ℝ,
      let T := fun a : (ℝ × ℝ) × ℝ ↦ displacedTraces g k a.1 (S a)
      AnalyticAt ℝ S (p,0) ∧ AnalyticAt ℝ T (p,0) ∧
      AnalyticAt ℝ cx p ∧ AnalyticAt ℝ cy p ∧ 0 < cx p ∧ 0 < cy p ∧
      HasDerivAt (fun h : ℝ ↦ (T (p,h)).1) (-cx p) 0 ∧
      HasDerivAt (fun h : ℝ ↦ (T (p,h)).2) (-cy p) 0 ∧
      (∀ᶠ l in 𝓝 p, S (l,0) = 0 ∧ T (l,0) = (candidateEdgeValues g k l).2) ∧
      (∀ᶠ a in 𝓝 (p,(0 : ℝ)), H (a.1,S a) = a.2 ∧
        scalarSpectral g k a.1.1 a.1.2 (W a.1+S a) = (candidateEdgeValues g k a.1).1+a.2^2 ∧
        (0 < a.2 ↔ W a.1 + S a < W a.1)) := by
  intro H W cx cy
  obtain ⟨S,hS,h0,hd,haxis,_,hr⟩ := exists_joint_signed_edge_inverse hg hk hx hy
  let b := (p,(0 : ℝ))
  let V (a : (ℝ × ℝ) × ℝ) := W a.1 + S a
  let w := W p
  have hV0 : V b = w := by simp [V,b,w,h0]
  have hw : 0 < w := (stationaryPoint_spec hg hk hx hy).1
  have hW : ContDiffAt ℝ ω W p := (stationaryPoint_analyticOnNhd hg hk p ⟨hx,hy⟩).contDiffAt
  have hV : ContDiffAt ℝ ω V b :=
    (ContDiffAt.comp (f := Prod.fst) (g := W) b hW contDiffAt_fst).add hS.contDiffAt
  have ht := scalarSpectral_joint_analyticAt hg hk hx hy hw
  have htV := ht.fun_comp_of_eq (contDiffAt_fst.prodMk hV).analyticAt (Prod.ext rfl hV0)
  have htp := (scalar_dyson_solution hg hk hx hy hw).1
  have htn : scalarSpectral g k p.1 p.2 (V b) ≠ 0 := by rw [hV0]; exact htp.ne'
  have hxi {γ : ℝ} {l : (ℝ × ℝ) × ℝ → ℝ} (hγ : 0 < γ) (hl : 0 < l b)
      (ha : ContDiffAt ℝ ω l b) :
      AnalyticAt ℝ (fun a ↦ scalarXi γ (l a) (V a)) b :=
    (scalarXi_joint_analyticAt hγ hl hw.le).fun_comp_of_eq (ha.prodMk hV).analyticAt (Prod.ext rfl hV0)
  have hu := (hxi (l := fun a ↦ a.1.1) hg hx (by fun_prop)).fun_div htV htn
  have hv := (hxi (l := fun a ↦ a.1.2) hk hy (by fun_prop)).fun_div htV htn
  have hb := (edgeQuadraticFactor_at_zero hg hk hx hy).2
  have hB : ContDiffAt ℝ ω (fun l : ℝ × ℝ ↦ edgeQuadraticFactor g k (l,0)) p :=
    ((edgeQuadraticFactor_analyticAt hg hk hx hy (s := 0) (by simpa using hw)).fun_comp_of_eq
      (show AnalyticAt ℝ (fun l : ℝ × ℝ ↦ (l,(0 : ℝ))) p by fun_prop) rfl).contDiffAt
  have hE : ContDiffAt ℝ ω (fun l ↦ (candidateEdgeValues g k l).1) p :=
    contDiffAt_fst.comp p (candidateEdgeValues_analyticOnNhd hg hk p ⟨hx,hy⟩).contDiffAt
  have slope {γ : ℝ} {l : ℝ × ℝ → ℝ} (hγ : 0 < γ) (hl : 0 < l p) (ha : ContDiffAt ℝ ω l p) :
      AnalyticAt ℝ (fun q ↦ signedTraceSlope g k γ (l q) q) p := by
    have hD := (scalar_root_spec hγ hl hw.le).1
    have he : 0 < (candidateEdgeValues g k p).1 := htp
    change AnalyticAt ℝ (fun q ↦ 1 / ((candidateEdgeValues g k q).1 *
      Real.sqrt ((1+γ+l q)^2-4*γ+4*l q*W q) * Real.sqrt (edgeQuadraticFactor g k (q,0)))) p
    apply ContDiffAt.analyticAt
    fun_prop (disch := first | exact hD.ne' | exact hb.ne' | positivity)
  have hVh : AnalyticAt ℝ (fun h : ℝ ↦ V (p,h)) 0 :=
    hV.analyticAt.fun_comp_of_eq (show AnalyticAt ℝ (fun h : ℝ ↦ (p,h)) 0 by fun_prop) rfl
  have hVd : deriv (fun h : ℝ ↦ V (p,h)) 0 = -1 / Real.sqrt (edgeQuadraticFactor g k b) :=
    (hd.const_add (W p)).deriv
  have dt : deriv (scalarSpectral g k p.1 p.2) w = 0 := by
    rw [(scalarSpectral_hasDerivAt hg hk hx hy hw).deriv, (stationaryPoint_spec hg hk hx hy).2, zero_div]
  have ht0 := scalarSpectral_analyticAt hg hk hx hy hw
  obtain ⟨hcx,dx,_⟩ := scalar_trace_signed_expansion hg hx hw.le hb ht0 htp dt hVh hV0 hVd
  obtain ⟨hcy,dy,_⟩ := scalar_trace_signed_expansion hk hy hw.le hb ht0 htp dt hVh hV0 hVd
  refine ⟨S,hS,(hu.contDiffAt.prodMk hv.contDiffAt).analyticAt,
    slope hg hx contDiffAt_fst,slope hk hy contDiffAt_snd,hcx,hcy,dx,dy,?_,?_⟩
  · filter_upwards [haxis] with l hl
    exact ⟨hl,by simp [hl,displacedTraces,candidateEdgeValues]⟩
  · filter_upwards [hr] with a ha
    exact ⟨ha.2.1,ha.2.2.2⟩

end Papers.arxiv_2612_50207.SphericalDesign
