/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.AnalyticStationaryPoint
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! # The candidate bulk edge and boundary traces in Appendix A -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Set Filter
open scoped Topology ContDiff

/-- The candidate edge and its two boundary traces, in the order (t, u, v). -/
noncomputable def candidateEdgeValues (g k : ℝ) (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let w := stationaryPoint g k p
  let t := scalarSpectral g k p.1 p.2 w
  (t, scalarXi g p.1 w / t, scalarXi k p.2 w / t)

/-- The scaled trace of either view is analytic in its penalty and scalar coordinate.
The discriminant stays positive also at w = 0. -/
theorem scalarXi_joint_analyticAt {g l w : ℝ} (hg : 0 < g) (hl : 0 < l) (hw : 0 ≤ w) :
    AnalyticAt ℝ (fun z : ℝ × ℝ ↦ scalarXi g z.1 z.2) (l, w) := by
  have hD := (scalar_root_spec hg hl hw).1
  apply ContDiffAt.analyticAt
  unfold scalarXi SphericalPath.z
  fun_prop (disch := first | exact hD.ne' | positivity)

/-- The positive square root of q is jointly analytic in (λₓ, λᵧ, w). -/
theorem scalarSpectral_joint_analyticAt {g k : ℝ} {p : ℝ × ℝ} {w : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2) (hw : 0 < w) :
    AnalyticAt ℝ (fun z : (ℝ × ℝ) × ℝ ↦ scalarSpectral g k z.1.1 z.1.2 z.2) (p, w) := by
  have hq := scalarSpectralSq_joint_analyticAt hg hk hx hy hw
  have hp := Real.sqrt_pos.mp (scalar_dyson_solution hg hk hx hy hw).1
  exact (hq.contDiffAt.sqrt hp.ne').analyticAt

/-- At fixed positive aspect ratios the triple (t, u, v) evaluated at wₑ is
jointly real analytic on the open positive penalty quadrant. -/
theorem candidateEdgeValues_analyticOnNhd {g k : ℝ} (hg : 0 < g) (hk : 0 < k) :
    AnalyticOnNhd ℝ (candidateEdgeValues g k) (Ioi 0 ×ˢ Ioi 0) := by
  intro p hp
  obtain ⟨hx, hy⟩ := hp
  let W := stationaryPoint g k
  let t (l : ℝ × ℝ) := scalarSpectral g k l.1 l.2 (W l)
  have hW : ContDiffAt ℝ ω W p := (stationaryPoint_analyticOnNhd hg hk p ⟨hx, hy⟩).contDiffAt
  have hw : 0 < W p := (stationaryPoint_spec hg hk hx hy).1
  have ht : AnalyticAt ℝ t p :=
    (scalarSpectral_joint_analyticAt hg hk hx hy hw).fun_comp_of_eq
      (show AnalyticAt ℝ (fun l : ℝ × ℝ ↦ (l, W l)) p from
        (contDiffAt_id.prodMk hW).analyticAt) rfl
  have htpos : 0 < t p := (scalar_dyson_solution hg hk hx hy hw).1
  have hx' : AnalyticAt ℝ (fun l : ℝ × ℝ ↦ scalarXi g l.1 (W l)) p :=
    (scalarXi_joint_analyticAt hg hx hw.le).fun_comp_of_eq
      (show AnalyticAt ℝ (fun l : ℝ × ℝ ↦ (l.1, W l)) p from
        (contDiffAt_fst.prodMk hW).analyticAt) rfl
  have hy' : AnalyticAt ℝ (fun l : ℝ × ℝ ↦ scalarXi k l.2 (W l)) p :=
    (scalarXi_joint_analyticAt hk hy hw.le).fun_comp_of_eq
      (show AnalyticAt ℝ (fun l : ℝ × ℝ ↦ (l.2, W l)) p from
        (contDiffAt_snd.prodMk hW).analyticAt) rfl
  have hu := hx'.fun_div ht htpos.ne'
  have hv := hy'.fun_div ht htpos.ne'
  exact (ht.contDiffAt.prodMk (hu.contDiffAt.prodMk hv.contDiffAt)).analyticAt

/-- The stationary value lies strictly below one, since q increases on the
right of its stationary point and has limit one at infinity. -/
theorem scalarSpectral_stationary_lt_one {g k : ℝ} {p : ℝ × ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2) :
    scalarSpectral g k p.1 p.2 (stationaryPoint g k p) < 1 := by
  let q := scalarSpectralSq g k p.1 p.2
  obtain ⟨e, he, _, hright⟩ := exists_stationary_deriv_sign hg hk hx hy
  have hmono : StrictMonoOn q (Ici e) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici e)
    · intro a ha
      exact (scalarSpectralSq_analyticAt hg hk hx hy (he.1.1.trans_le ha)).continuousAt.continuousWithinAt
    · intro a ha
      exact hright a (by simpa only [interior_Ici, mem_Ioi] using ha)
  have hstep : e < e + 1 := by linarith
  have hle : q (e + 1) ≤ 1 := by
    apply ge_of_tendsto (scalarSpectralSq_tendsto_one g k p.1 p.2)
    filter_upwards [eventually_ge_atTop (e + 1)] with a ha
    exact hmono.monotoneOn hstep.le (hstep.le.trans ha) ha
  have hq : q e < 1 := (hmono le_rfl hstep.le hstep).trans_le hle
  rw [show stationaryPoint g k p = e from he.csInf_eq]
  exact (Real.sqrt_lt' zero_lt_one).2 (by simpa using hq)

/-- The candidate edge is in (0,1), the two traces are positive, and the
resulting triple solves the bulk Dyson equations with scalar coordinate wₑ. -/
theorem candidateEdgeValues_spec {g k : ℝ} {p : ℝ × ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2) :
    let (t, u, v) := candidateEdgeValues g k p
    t ∈ Ioo 0 1 ∧ 0 < u ∧ 0 < v ∧ BulkDysonEquations g k p.1 p.2 t u v ∧
      dysonParameter t u v = stationaryPoint g k p := by
  obtain ⟨ht, hu, hv, hDyson, hw⟩ :=
    scalar_dyson_solution hg hk hx hy (stationaryPoint_spec hg hk hx hy).1
  exact ⟨⟨ht, scalarSpectral_stationary_lt_one hg hk hx hy⟩, hu, hv, hDyson, hw⟩

end Papers.arxiv_2612_50207.SphericalDesign
