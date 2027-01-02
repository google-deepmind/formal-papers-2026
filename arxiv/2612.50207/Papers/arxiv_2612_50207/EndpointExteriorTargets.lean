/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.BulkTraceCompactStability
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Tactic

/-! # Continuity of the exterior trace targets at spectral level one -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Set Matrix
open scoped Topology

/-- At every level strictly above the edge the scalar exterior inverse is continuous.
The spectral map has negative derivative on the branch before the stationary point. -/
theorem exteriorScalarInverse_continuousAt {g k : ℝ} {p : ℝ × ℝ} {t : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2)
    (ht : (candidateEdgeValues g k p).1 < t) : ContinuousAt (exteriorScalarInverse g k p) t := by
  let w := exteriorScalarInverse g k p t
  let T := scalarSpectral g k p.1 p.2
  obtain ⟨hw, hTw⟩ := exteriorScalarInverse_spec hg hk hx hy ht
  have hw' : w ∈ Ioo 0 (stationaryPoint g k p) := hw
  have hTw' : T w = t := hTw
  have hT : AnalyticAt ℝ T w := scalarSpectral_analyticAt hg hk hx hy hw'.1
  obtain ⟨a, ha, hleft, _⟩ := exists_stationary_deriv_sign hg hk hx hy
  have hwa : w < a := hw'.2.trans_eq (show stationaryPoint g k p = a from ha.csInf_eq)
  have hneg : deriv T w < 0 := by
    rw [show deriv T w = _ from (scalarSpectral_hasDerivAt hg hk hx hy hw'.1).deriv]
    exact div_neg_of_neg_of_pos (hleft w ⟨hw'.1, hwa⟩)
      (mul_pos (by norm_num) (scalar_dyson_solution hg hk hx hy hw'.1).1)
  have hlevels : ∀ᶠ z in 𝓝 w, (candidateEdgeValues g k p).1 < T z :=
    hT.continuousAt.tendsto.eventually_const_lt (by rwa [hTw'])
  have hinv : ∀ᶠ z in 𝓝 w, exteriorScalarInverse g k p (T z) = z := by
    filter_upwards [Ioo_mem_nhds hw'.1 hw'.2, hlevels] with z hz hlevel
    exact (existsUnique_exterior_scalar hg hk hx hy hlevel).unique
      (exteriorScalarInverse_spec hg hk hx hy hlevel) ⟨hz, rfl⟩
  have h := (hT.hasStrictDerivAt.to_local_left_inverse hneg.ne hinv).hasDerivAt.continuousAt
  rwa [hTw'] at h

/-- The two deterministic marginal trace targets vary continuously at one. Positive
ridge penalties place this level strictly above the candidate edge. -/
theorem exteriorTracePair_continuousAt_one {g k x y : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) :
    ContinuousAt (exteriorTracePair g k x y) 1 := by
  let W := exteriorScalarInverse g k (x,y)
  have he : (candidateEdgeValues g k (x,y)).1 < 1 := scalarSpectral_stationary_lt_one hg hk hx hy
  have hW : ContinuousAt W 1 := exteriorScalarInverse_continuousAt hg hk hx hy he
  have hw : 0 ≤ W 1 := (exteriorScalarInverse_spec hg hk hx hy he).1.1.le
  have slice {γ l : ℝ} (hγ : 0 < γ) (hl : 0 < l) :
      ContinuousAt (fun t ↦ scalarXi γ l (W t) / t) 1 := by
    have h := (scalarXi_joint_analyticAt hγ hl hw).continuousAt.comp_of_eq
      (continuousAt_const.prodMk hW : ContinuousAt (fun t ↦ (l, W t)) 1) rfl
    exact h.div continuousAt_id one_ne_zero
  exact (slice hg hx).prodMk (slice hk hy)

/-- At one the limiting two by two trace matrix is a scalar multiple of the
rank-one coefficient matrix, with a strictly positive denominator. -/
theorem exteriorDysonTrace_one {g k x y : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hx : 0 < x) (hy : 0 < y) :
    let z := exteriorTracePair g k x y 1
    0 < 1 + z.1 + z.2 ∧ dysonTraceMatrix 1 z.1 z.2 = (1 + z.1 + z.2)⁻¹ • dysonCoefficient 1 := by
  intro z
  have he : (candidateEdgeValues g k (x,y)).1 < 1 := scalarSpectral_stationary_lt_one hg hk hx hy
  have hw := (exteriorScalarInverse_spec hg hk hx hy he).1.1.le
  have hu : 0 < z.1 := by simpa [z, exteriorTracePair] using (scalarXi_spec hg hx hw).1
  have hv : 0 < z.2 := by simpa [z, exteriorTracePair] using (scalarXi_spec hk hy hw).1
  have h : 0 < 1 + z.1 + z.2 := by positivity
  exact ⟨h, dysonTraceMatrix_one h.ne'⟩

/-- Every deterministic effective-block trace target varies continuously at one. -/
theorem exteriorDysonTrace_entry_continuousAt_one {g k x y : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) (i j : Fin 2) :
    ContinuousAt (fun t ↦ dysonTraceMatrix t (exteriorTracePair g k x y t).1
      (exteriorTracePair g k x y t).2 i j) 1 := by
  let z := exteriorTracePair g k x y
  let D (t : ℝ) := dysonDenom t (z t).1 (z t).2
  have h := exteriorTracePair_continuousAt_one hg hk hx hy
  have hu : ContinuousAt (fun t ↦ (z t).1) 1 := h.fst
  have hv : ContinuousAt (fun t ↦ (z t).2) 1 := h.snd
  have hd : ContinuousAt D 1 := by unfold D dysonDenom; fun_prop
  have hn : D 1 ≠ 0 := by
    simpa [D, z, dysonDenom, add_assoc] using (exteriorDysonTrace_one hg hk hx hy).1.ne'
  let F (t : ℝ) := !![(t + (t^2-1)*(z t).2)/D t, -1/D t;
                      -1/D t, (t + (t^2-1)*(z t).1)/D t]
  have hF : ContinuousAt (fun t ↦ F t i j) 1 := by
    fin_cases i <;> fin_cases j
    · change ContinuousAt (fun t ↦ (t + (t^2-1)*(z t).2)/D t) 1
      fun_prop (disch := exact hn)
    · exact continuousAt_const.div hd hn
    · exact continuousAt_const.div hd hn
    · change ContinuousAt (fun t ↦ (t + (t^2-1)*(z t).1)/D t) 1
      fun_prop (disch := exact hn)
  apply hF.congr
  filter_upwards [hd.eventually_ne hn] with t ht
  exact congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A i j) (dysonTraceMatrix_entries ht).symm

end Papers.arxiv_2612_50207.SphericalDesign
