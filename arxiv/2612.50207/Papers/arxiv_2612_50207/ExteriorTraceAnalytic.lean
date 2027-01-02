/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.BulkTraceCompactStability
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Tactic

/-! # Analyticity of the marginal traces above the candidate bulk edge -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Set
open scoped Topology

/-- Above the candidate edge the decreasing scalar branch has nonzero derivative.
Its local analytic inverse agrees with the exterior coordinate selected on the full interval. -/
theorem exteriorScalarInverse_analyticAt {g k : ℝ} {p : ℝ × ℝ} {t : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2)
    (ht : (candidateEdgeValues g k p).1 < t) :
    AnalyticAt ℝ (exteriorScalarInverse g k p) t := by
  let T := scalarSpectral g k p.1 p.2
  let w := exteriorScalarInverse g k p t
  obtain ⟨hw, htw⟩ := exteriorScalarInverse_spec hg hk hx hy ht
  have heq : T w = t := htw
  have ha : AnalyticAt ℝ T w := scalarSpectral_analyticAt hg hk hx hy hw.1
  have hn : deriv T w ≠ 0 := by
    obtain ⟨a, hmin, hleft, _⟩ := exists_stationary_deriv_sign hg hk hx hy
    have hwa : w ∈ Ioo 0 a := by
      rw [← show stationaryPoint g k p = a from hmin.csInf_eq]
      exact hw
    exact (show deriv T w < 0 by
      rw [show deriv T w = _ from (scalarSpectral_hasDerivAt hg hk hx hy hw.1).deriv]
      exact div_neg_of_neg_of_pos (hleft w hwa)
        (mul_pos (by norm_num) (scalar_dyson_solution hg hk hx hy hw.1).1)).ne
  have hlevels : ∀ᶠ z in 𝓝 w, (candidateEdgeValues g k p).1 < T z :=
    ha.continuousAt.tendsto.eventually_const_lt (by rwa [heq])
  rw [← heq]
  apply (analyticAt_comp_iff_of_deriv_ne_zero ha hn).mp
  apply analyticAt_id.congr
  filter_upwards [Ioo_mem_nhds hw.1 hw.2, hlevels] with z hz hlevel
  exact ((existsUnique_exterior_scalar hg hk hx hy hlevel).unique
    (exteriorScalarInverse_spec hg hk hx hy hlevel) ⟨hz, rfl⟩).symm

/-- At fixed positive aspect ratios and ridge penalties, both marginal exterior traces are real
analytic in the spectral level throughout the open interval above the candidate edge. -/
theorem exteriorTracePair_analyticAt {g k x y t : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (ht : (candidateEdgeValues g k (x, y)).1 < t) :
    AnalyticAt ℝ (exteriorTracePair g k x y) t := by
  let W := exteriorScalarInverse g k (x, y)
  have hW : AnalyticAt ℝ W t := exteriorScalarInverse_analyticAt hg hk hx hy ht
  have hw : 0 < W t := (exteriorScalarInverse_spec hg hk hx hy ht).1.1
  have htpos : 0 < t := lt_trans (candidateEdgeValues_spec (p := (x, y)) hg hk hx hy).1.1 ht
  have htrace {γ l : ℝ} (hγ : 0 < γ) (hl : 0 < l) :
      AnalyticAt ℝ (fun s ↦ scalarXi γ l (W s) / s) t := by
    have h := (scalarXi_joint_analyticAt hγ hl hw.le).fun_comp_of_eq
      (show AnalyticAt ℝ (fun s ↦ (l, W s)) t from
        (contDiffAt_const.prodMk hW.contDiffAt).analyticAt) rfl
    exact h.fun_div analyticAt_id htpos.ne'
  exact ((htrace hg hx).contDiffAt.prodMk (htrace hk hy).contDiffAt).analyticAt

end Papers.arxiv_2612_50207.SphericalDesign
