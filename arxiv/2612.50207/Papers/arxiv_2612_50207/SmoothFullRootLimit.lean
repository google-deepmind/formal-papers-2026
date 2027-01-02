/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.AnalyticSignalCoordinate
public import Papers.arxiv_2612_50207.ContinuousFullRootLimit
public import Papers.arxiv_2612_50207.JointQuadraticFactor
public import Papers.arxiv_2612_50207.PositivePartSquare
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! # The limiting leading ridge root at the detection threshold (Proposition A.2) -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Set
open scoped Topology ContDiff

variable {g k ρ : ℝ} {p : ℝ × ℝ}

private theorem edge_analyticAt (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2) :
    AnalyticAt ℝ (fun z ↦ (candidateEdgeValues g k z).1) p :=
  (contDiffAt_fst.comp p (candidateEdgeValues_analyticOnNhd hg hk p ⟨hx,hy⟩).contDiffAt).analyticAt

/-- At a transition there is an analytic signed coordinate h. Its sign selects the
informative side and the excess of the limiting leading root over the edge is (max h 0)². -/
theorem exists_fullRootLimit_smooth_join (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2)
    (hc : scalarCriticalSquaredCorrelation g k p.1 p.2 (stationaryPoint g k p) = ρ^2) :
    ∃ h : (ℝ × ℝ) → ℝ, AnalyticAt ℝ h p ∧ h p = 0 ∧ ∀ᶠ z in 𝓝 p,
      (0 < h z ↔ scalarCriticalSquaredCorrelation g k z.1 z.2 (stationaryPoint g k z) < ρ^2) ∧
      fullRootLimit g k ρ z = (candidateEdgeValues g k z).1 + (max (h z) 0)^2 := by
  let W := stationaryPoint g k
  obtain ⟨ψ,hψ,hbase,hlocal⟩ := exists_analytic_signalCoordinate hg hk hx hy
    (stationaryPoint_spec hg hk hx hy).1 hc
  let d := fun z ↦ ψ z - W z
  let B := fun z ↦ edgeQuadraticFactor g k (z,d z)
  let h := fun z ↦ -(d z) * Real.sqrt (B z)
  have hd₀ : d p = 0 := sub_eq_zero.mpr hbase
  have hW := stationaryPoint_analyticOnNhd hg hk p ⟨hx,hy⟩
  have hd : ContDiffAt ℝ ω d p := hψ.contDiffAt.sub hW.contDiffAt
  have hpair : AnalyticAt ℝ (fun z ↦ (z,d z)) p := (contDiffAt_id.prodMk hd).analyticAt
  have hB : AnalyticAt ℝ B p :=
    (edgeQuadraticFactor_analyticAt (p := p) (s := 0) hg hk hx hy
      (by simpa only [add_zero] using (stationaryPoint_spec hg hk hx hy).1)).fun_comp_of_eq
        hpair (Prod.ext rfl hd₀)
  have hb : 0 < B p := by simpa only [B,hd₀] using (edgeQuadraticFactor_at_zero hg hk hx hy).2
  have hh : AnalyticAt ℝ h p := (hd.neg.mul (hB.contDiffAt.sqrt hb.ne')).analyticAt
  refine ⟨h,hh,by simp [h,hd₀],?_⟩
  have hpos : Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) ∈ 𝓝 p := (isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hx,hy⟩
  filter_upwards [hlocal,hpos,hB.continuousAt.tendsto.eventually_const_lt hb] with z hz hpz hBz
  obtain ⟨hw,hr,hmin⟩ := hz
  have hWz := (stationaryPoint_spec hg hk hpz.1 hpz.2).1
  have hanti := scalarCriticalSquaredCorrelation_strictAntiOn hg hk hpz.1 hpz.2
  have hsign : 0 < h z ↔ ψ z < W z := by
    change 0 < -(ψ z - W z) * Real.sqrt (B z) ↔ _
    rw [mul_pos_iff_of_pos_right (Real.sqrt_pos.mpr hBz), neg_pos, sub_neg]
  constructor
  · rw [hsign, ← hr]
    constructor
    · exact fun hlt ↦ hanti hw hWz hlt
    · intro hlt
      by_contra! hle
      exact hlt.not_ge (hanti.antitoneOn hWz hw hle)
  · change scalarSpectral g k z.1 z.2 (performanceCoordinate g k ρ z) = _
    rw [hmin]
    by_cases hi : ψ z < W z
    · rw [min_eq_right hi.le,max_eq_left (hsign.mpr hi).le]
      have hsum : W z + d z = ψ z := by dsimp only [d]; ring
      have hf := edgeQuadraticFactor_identity (p := z) (s := d z) hg hk hpz.1 hpz.2
        (show 0 < W z + d z from hsum.symm ▸ hw)
      change scalarSpectral g k z.1 z.2 (W z + d z) - _ = (d z)^2 * B z at hf
      rw [hsum] at hf
      change _ = _ + (-(d z) * Real.sqrt (B z))^2
      rw [mul_pow,neg_sq,Real.sq_sqrt hBz.le]
      linarith only [hf]
    · rw [min_eq_left (le_of_not_gt hi),max_eq_right (le_of_not_gt (hi ∘ hsign.mp))]
      simp only [zero_pow (by decide : 2 ≠ 0),add_zero]
      rfl

/-- On each strict side of the threshold the limiting root is analytic in the two penalties. -/
theorem fullRootLimit_analyticAt_of_ne_threshold (hg : 0 < g) (hk : 0 < k)
    (hx : 0 < p.1) (hy : 0 < p.2)
    (hne : scalarCriticalSquaredCorrelation g k p.1 p.2 (stationaryPoint g k p) ≠ ρ^2) :
    AnalyticAt ℝ (fullRootLimit g k ρ) p := by
  let W := stationaryPoint g k
  have hW := stationaryPoint_analyticOnNhd hg hk p ⟨hx,hy⟩
  rcases lt_or_gt_of_ne hne with hsup | hsub
  · let w := performanceCoordinate g k ρ p
    obtain ⟨hw,hr⟩ := performanceCoordinate_outlier_spec hg hk hx hy hsup
    obtain ⟨ψ,hψ,h₀,hlocal⟩ := exists_analytic_signalCoordinate hg hk hx hy hw.1 hr
    have hpair : AnalyticAt ℝ (fun z ↦ (z,ψ z)) p := (contDiffAt_id.prodMk hψ.contDiffAt).analyticAt
    have hT := (scalarSpectral_joint_analyticAt hg hk hx hy hw.1).fun_comp_of_eq hpair
      (Prod.ext rfl h₀)
    apply hT.congr
    have hlt : ψ p < W p := h₀.symm ▸ hw.2
    filter_upwards [hlocal,hψ.continuousAt.eventually_lt hW.continuousAt hlt] with z hz hl
    change scalarSpectral g k z.1 z.2 (ψ z) = scalarSpectral g k z.1 z.2 _
    rw [hz.2.2,min_eq_right hl.le]
  · have hC := (scalarCriticalSquaredCorrelation_joint_analyticAt hg hk hx hy
        (stationaryPoint_spec hg hk hx hy).1).fun_comp_of_eq
      (show AnalyticAt ℝ (fun z ↦ (z,W z)) p from (contDiffAt_id.prodMk hW.contDiffAt).analyticAt) rfl
    apply (edge_analyticAt hg hk hx hy).congr
    filter_upwards [hC.continuousAt.tendsto.eventually_const_lt hsub] with z hz
    change _ = scalarSpectral g k z.1 z.2 (performanceCoordinate g k ρ z)
    rw [performanceCoordinate_eq_stationary hz.le]
    rfl

/-- The limiting leading root and its logarithm are continuously differentiable throughout
the positive penalty quadrant, including at the detection threshold. -/
theorem fullRootLimit_contDiffAt_one (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2) :
    ContDiffAt ℝ 1 (fullRootLimit g k ρ) p ∧
      ContDiffAt ℝ 1 (fun z ↦ Real.log (fullRootLimit g k ρ z)) p := by
  have hs : ContDiffAt ℝ 1 (fullRootLimit g k ρ) p := by
    by_cases hc : scalarCriticalSquaredCorrelation g k p.1 p.2 (stationaryPoint g k p) = ρ^2
    · obtain ⟨h,ha,_,hj⟩ := exists_fullRootLimit_smooth_join hg hk hx hy hc
      have hsq : ContDiffAt ℝ 1 (fun z ↦ (max (h z) 0)^2) p :=
        contDiff_posPart_sq.contDiffAt.comp p ha.contDiffAt
      exact ((edge_analyticAt hg hk hx hy).contDiffAt.add hsq).congr_of_eventuallyEq
        (hj.mono fun _ hz ↦ hz.2)
    · exact (fullRootLimit_analyticAt_of_ne_threshold hg hk hx hy hc).contDiffAt
  have hpos : 0 < fullRootLimit g k ρ p :=
    (scalar_dyson_solution hg hk hx hy (performanceCoordinate_spec (ρ := ρ) hg hk hx hy).1).1
  exact ⟨hs,hs.log hpos.ne'⟩

/-- At threshold equality the penalty derivative of log s is exactly the derivative of
the log noise edge. -/
theorem log_fullRootLimit_fderiv_eq_log_edge (hg : 0 < g) (hk : 0 < k)
    (hx : 0 < p.1) (hy : 0 < p.2)
    (hc : scalarCriticalSquaredCorrelation g k p.1 p.2 (stationaryPoint g k p) = ρ^2) :
    fderiv ℝ (fun z ↦ Real.log (fullRootLimit g k ρ z)) p =
      fderiv ℝ (fun z ↦ Real.log (candidateEdgeValues g k z).1) p := by
  let e (z : ℝ × ℝ) := (candidateEdgeValues g k z).1
  obtain ⟨h,ha,h₀,hj⟩ := exists_fullRootLimit_smooth_join hg hk hx hy hc
  have he : HasFDerivAt e (fderiv ℝ e p) p :=
    (edge_analyticAt hg hk hx hy).differentiableAt.hasFDerivAt
  have hd : HasDerivAt (fun x : ℝ ↦ (max x 0)^2) 0 (h p) := by
    simpa only [h₀,max_self,mul_zero] using hasDerivAt_posPart_sq (h p)
  have hz : HasFDerivAt (𝕜 := ℝ) (fun z ↦ (max (h z) 0)^2) 0 p := by
    simpa only [zero_smul,Function.comp_def] using hd.comp_hasFDerivAt p ha.differentiableAt.hasFDerivAt
  have hs : HasFDerivAt (fullRootLimit g k ρ) (fderiv ℝ e p) p := by
    have hadd : HasFDerivAt (fun z ↦ e z + (max (h z) 0)^2) (fderiv ℝ e p) p := by
      simpa only [add_zero] using he.fun_add hz
    exact hadd.congr_of_eventuallyEq (hj.mono fun _ ht ↦ ht.2)
  have heq : fullRootLimit g k ρ p = e p := by
    simpa only [h₀,max_self,zero_pow (by decide : 2 ≠ 0),add_zero] using hj.self_of_nhds.2
  have hp : 0 < e p := (candidateEdgeValues_spec hg hk hx hy).1.1
  exact (hs.log (heq.symm ▸ hp.ne')).fderiv.trans
    (by rw [heq]; exact (he.log hp.ne').fderiv.symm)

end Papers.arxiv_2612_50207.SphericalDesign
