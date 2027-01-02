/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.JointTraceRemainder
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic

/-! # Uniform signed trace expansions on compact sets of penalties -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Set
open scoped Topology ContDiff

private abbrev P := ℝ × ℝ
private abbrev Z := (ℝ × ℝ) × ℝ

-- On the positive scalar branch, the level and the choice of side determine w.
private theorem level_unique {g k : ℝ} {p : P} {v w : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hp : p ∈ Ioi 0 ×ˢ Ioi 0) (hv : 0 < v) (hw : 0 < w)
    (ht : scalarSpectral g k p.1 p.2 v = scalarSpectral g k p.1 p.2 w)
    (hside : v < stationaryPoint g k p ↔ w < stationaryPoint g k p) : v = w := by
  let q := scalarSpectralSq g k p.1 p.2
  obtain ⟨e,he,hleft,hright⟩ := exists_stationary_deriv_sign hg hk hp.1 hp.2
  rw [show stationaryPoint g k p = e from he.csInf_eq] at hside
  have sq {u : ℝ} (hu : 0 < u) : scalarSpectral g k p.1 p.2 u ^ 2 = q u :=
    Real.sq_sqrt (Real.sqrt_pos.mp (scalar_dyson_solution hg hk hp.1 hp.2 hu).1).le
  have heq : q v = q w := by rw [← sq hv, ← sq hw, ht]
  by_cases hv' : v < e
  · have hm : StrictAntiOn q (Ioo 0 e) := by
      apply strictAntiOn_of_deriv_neg (convex_Ioo 0 e)
      · intro u hu
        exact (scalarSpectralSq_analyticAt hg hk hp.1 hp.2 hu.1).continuousAt.continuousWithinAt
      · intro u hu
        exact hleft u (interior_subset hu)
    exact hm.injOn ⟨hv,hv'⟩ ⟨hw,hside.mp hv'⟩ heq
  · have hm : StrictMonoOn q (Ici e) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici e)
      · intro u hu
        exact (scalarSpectralSq_analyticAt hg hk hp.1 hp.2
          (he.1.1.trans_le hu)).continuousAt.continuousWithinAt
      · intro u hu
        exact hright u (by simpa only [interior_Ici,mem_Ioi] using hu)
    exact hm.injOn (le_of_not_gt hv') (le_of_not_gt (mt hside.mpr hv')) heq

/-- The scalar edge equation and choice of side for displacement s. -/
def OnSignedBranch (g k : ℝ) (a : (ℝ × ℝ) × ℝ) (s : ℝ) : Prop :=
  let w := stationaryPoint g k a.1
  0 < w+s ∧ scalarSpectral g k a.1.1 a.1.2 (w+s) = (candidateEdgeValues g k a.1).1+a.2^2 ∧
    (0 < a.2 ↔ w+s < w)

/-- The displacement of the positive scalar solution on the side specified by h.
The value outside the domain of this branch is immaterial. -/
noncomputable def signedEdgeDisplacement (g k : ℝ) (a : (ℝ × ℝ) × ℝ) : ℝ :=
  Classical.epsilon (OnSignedBranch g k a)

/-- Local signed inverses agree at any point where both represent a positive
scalar solution at the specified level and on the specified side. -/
theorem signedEdgeDisplacement_eq {g k : ℝ} {a : (ℝ × ℝ) × ℝ} {s : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < a.1.1) (hy : 0 < a.1.2)
    (hw : 0 < stationaryPoint g k a.1+s)
    (ht : scalarSpectral g k a.1.1 a.1.2 (stationaryPoint g k a.1+s) =
      (candidateEdgeValues g k a.1).1+a.2^2)
    (hside : 0 < a.2 ↔ stationaryPoint g k a.1+s < stationaryPoint g k a.1) :
    signedEdgeDisplacement g k a = s := by
  have h : OnSignedBranch g k a (signedEdgeDisplacement g k a) :=
    Classical.epsilon_spec (show ∃ r, OnSignedBranch g k a r from ⟨s,hw,ht,hside⟩)
  exact add_left_cancel (level_unique hg hk ⟨hx,hy⟩ h.1 hw (h.2.1.trans ht.symm)
    (h.2.2.symm.trans hside))

-- Complete the quotient by its limiting value along each vertical line.
private noncomputable def fillAxis (f : Z → ℝ) (a : Z) : ℝ :=
  if a.2 = 0 then limUnder (𝓝[≠] (0 : ℝ)) (fun h ↦ f (a.1,h)) else f a

private theorem fillAxis_eq {f R : Z → ℝ} {a : Z} (hc : ContinuousAt R a)
    (hf : ∀ᶠ z in 𝓝 a, z.2 ≠ 0 → f z = R z) : fillAxis f a = R a := by
  obtain ⟨p,h⟩ := a
  by_cases hz : h = 0
  · subst h
    have hj : ContinuousAt (fun u : ℝ ↦ (p,u)) 0 := continuousAt_const.prodMk continuousAt_id
    have heq : (fun u ↦ R (p,u)) =ᶠ[𝓝[≠] (0 : ℝ)] fun u ↦ f (p,u) := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hj.tendsto.eventually hf)]
        with u hu hfu
      exact (hfu hu).symm
    have hlim : Tendsto (fun u : ℝ ↦ R (p,u)) (𝓝[≠] 0) (𝓝 (R (p,0))) :=
      (hc.tendsto.comp hj.tendsto).mono_left nhdsWithin_le_nhds
    simpa [fillAxis] using (hlim.congr' heq).limUnder_eq
  · simpa [fillAxis,hz] using hf.self_of_nhds hz

private theorem fillAxis_germ {f R : Z → ℝ} {a : Z} (hR : AnalyticAt ℝ R a)
    (hf : ∀ᶠ z in 𝓝 a, z.2 ≠ 0 → f z = R z) : fillAxis f =ᶠ[𝓝 a] R := by
  filter_upwards [hR.eventually_analyticAt,hf.eventually_nhds] with z hz he
  exact fillAxis_eq hz.continuousAt he

/-- The identities and regularity of one signed scalar trace expansion at a point.
Here S is the displacement, and Rₓ and Rᵧ are the two quadratic remainders. -/
structure SignedTraceExpansionAt (g k : ℝ) (S Rₓ Rᵧ : (ℝ × ℝ) × ℝ → ℝ)
    (a : (ℝ × ℝ) × ℝ) : Prop where
  analytic_inverse : AnalyticAt ℝ S a
  analytic_traces : AnalyticAt ℝ (fun z : (ℝ × ℝ) × ℝ ↦ displacedTraces g k z.1 (S z)) a
  analytic_rx : AnalyticAt ℝ Rₓ a
  analytic_ry : AnalyticAt ℝ Rᵧ a
  signed_coord : signedEdgeCoordinate g k (a.1,S a) = a.2
  scalar_pos : 0 < stationaryPoint g k a.1 + S a
  level : scalarSpectral g k a.1.1 a.1.2 (stationaryPoint g k a.1 + S a) =
    (candidateEdgeValues g k a.1).1 + a.2^2
  side : 0 < a.2 ↔ stationaryPoint g k a.1 + S a < stationaryPoint g k a.1
  trace_x : (displacedTraces g k a.1 (S a)).1 = (candidateEdgeValues g k a.1).2.1 -
    signedTraceSlope g k g a.1.1 a.1 * a.2 + a.2^2 * Rₓ a
  trace_y : (displacedTraces g k a.1 (S a)).2 = (candidateEdgeValues g k a.1).2.2 -
    signedTraceSlope g k k a.1.2 a.1 * a.2 + a.2^2 * Rᵧ a

-- One pair of functions works at every positive penalty pair. Away from h=0
-- the expansion determines each remainder by division. Continuity fixes its value at zero.
private theorem exists_common_trace_remainders {g k : ℝ} (hg : 0 < g) (hk : 0 < k) :
    ∃ Rₓ Rᵧ : Z → ℝ, ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), ∀ᶠ a in 𝓝 (p,(0 : ℝ)),
      SignedTraceExpansionAt g k (signedEdgeDisplacement g k) Rₓ Rᵧ a := by
  let S := signedEdgeDisplacement g k
  let T (a : Z) := displacedTraces g k a.1 (S a)
  let E := candidateEdgeValues g k
  let W := stationaryPoint g k
  let cx (p : P) := signedTraceSlope g k g p.1 p
  let cy (p : P) := signedTraceSlope g k k p.2 p
  let fx (a : Z) := ((T a).1 - (E a.1).2.1 + cx a.1*a.2)/a.2^2
  let fy (a : Z) := ((T a).2 - (E a.1).2.2 + cy a.1*a.2)/a.2^2
  refine ⟨fillAxis fx,fillAxis fy,?_⟩
  intro p hp
  let b := (p,(0 : ℝ))
  obtain ⟨L,X,Y,aL,aT,aX,aY,_,_,_,_,_,_,h⟩ := exists_joint_signed_trace_expansions
    hg hk hp.1 hp.2
  have h₀ := h.self_of_nhds
  have hw := (stationaryPoint_spec hg hk hp.1 hp.2).1
  have hle : W p ≤ W p + L b :=
    le_of_not_gt fun hlt ↦ (lt_irrefl (0 : ℝ)) (h₀.2.2.1.mpr hlt)
  have hc : ContinuousAt (fun a : Z ↦ W a.1 + L a) b :=
    (ContinuousAt.comp (f := Prod.fst) (g := W) (x := b)
      (stationaryPoint_analyticOnNhd hg hk p hp).continuousAt continuousAt_fst).add aL.continuousAt
  have hpos : ∀ᶠ a in 𝓝 b, 0 < W a.1+L a :=
    hc.eventually (lt_mem_nhds (hw.trans_le hle))
  have hpen : ∀ᶠ a in 𝓝 b, a.1 ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) :=
    (show ContinuousAt (Prod.fst : Z → P) b from continuousAt_fst).eventually
      ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds hp)
  have hS : S =ᶠ[𝓝 b] L := by
    filter_upwards [h,hpos,hpen] with a ha hw' hp'
    exact signedEdgeDisplacement_eq hg hk hp'.1 hp'.2 hw' ha.2.1 ha.2.2.1
  have hT : T =ᶠ[𝓝 b] (fun a ↦ displacedTraces g k a.1 (L a)) :=
    hS.mono fun a ha ↦ congrArg (displacedTraces g k a.1) ha
  have divide {v e c h r : ℝ} (hr : v = e-c*h+h^2*r) (hn : h ≠ 0) :
      (v-e+c*h)/h^2 = r := by
    apply (div_eq_iff (pow_ne_zero 2 hn)).mpr
    rw [hr]
    ring
  have hX : fillAxis fx =ᶠ[𝓝 b] X := by
    apply fillAxis_germ aX
    filter_upwards [h,hT] with a ha ht
    intro hn
    apply divide _ hn
    exact (congrArg Prod.fst ht).trans ha.2.2.2.1
  have hY : fillAxis fy =ᶠ[𝓝 b] Y := by
    apply fillAxis_germ aY
    filter_upwards [h,hT] with a ha ht
    intro hn
    apply divide _ hn
    exact (congrArg Prod.snd ht).trans ha.2.2.2.2
  filter_upwards [(aL.congr hS.symm).eventually_analyticAt,(aT.congr hT.symm).eventually_analyticAt,
    (aX.congr hX.symm).eventually_analyticAt,(aY.congr hY.symm).eventually_analyticAt,
    hS,hX,hY,h,hpos] with a as' at' ax' ay' hs hx hy ha hv
  refine ⟨as',at',ax',ay',?_,?_,?_,?_,?_,?_⟩
  · simpa only [← hs] using ha.1
  · simpa only [← hs] using hv
  · simpa only [← hs] using ha.2.1
  · simpa only [← hs] using ha.2.2.1
  · simpa only [← hs,← hx] using ha.2.2.2.1
  · simpa only [← hs,← hy] using ha.2.2.2.2

/-- On every compact subset of the positive penalty quadrant, both signed trace
slopes admit a single strictly positive lower bound. -/
theorem compact_signed_trace_slope_lower_bound {g k : ℝ} {K : Set (ℝ × ℝ)}
    (hg : 0 < g) (hk : 0 < k) (hK : IsCompact K) (hpos : K ⊆ Ioi 0 ×ˢ Ioi 0) :
    ∃ c > 0, ∀ p ∈ K, c ≤ signedTraceSlope g k g p.1 p ∧ c ≤ signedTraceSlope g k k p.2 p := by
  let cx (p : P) := signedTraceSlope g k g p.1 p
  let cy (p : P) := signedTraceSlope g k k p.2 p
  have hm (p) (hp : p ∈ K) : ContinuousAt (fun q ↦ min (cx q) (cy q)) p ∧
      0 < min (cx p) (cy p) := by
    obtain ⟨_,_,_,ax,ay,hx,hy,_⟩ := exists_joint_signed_traces hg hk (hpos hp).1 (hpos hp).2
    exact ⟨ax.continuousAt.min ay.continuousAt,lt_min hx hy⟩
  by_cases hn : K.Nonempty
  · obtain ⟨p,hp,hmin⟩ := hK.exists_isMinOn hn (fun q hq ↦ (hm q hq).1.continuousWithinAt)
    exact ⟨_,(hm p hp).2,fun q hq ↦ le_min_iff.mp (isMinOn_iff.mp hmin q hq)⟩
  · exact ⟨1,zero_lt_one,fun q hq ↦ (hn ⟨q,hq⟩).elim⟩

private theorem compact_derivative_bound {A : Set Z} {f : Z → ℝ} (hA : IsCompact A)
    (hf : AnalyticOnNhd ℝ f A) (m : ℕ) :
    ∃ M : ℝ, ∀ a ∈ A, ‖iteratedFDeriv ℝ m f a‖ ≤ M := by
  have hc : ContinuousOn (fun a ↦ ‖iteratedFDeriv ℝ m f a‖) A := by
    intro a ha
    exact (((hf a ha).contDiffAt (n := ω)).continuousAt_iteratedFDeriv
      (show (m : ℕ∞ω) ≤ ω by simp)).norm.continuousWithinAt
  obtain ⟨M,hM⟩ := hA.bddAbove_image hc
  exact ⟨M,fun a ha ↦ hM (mem_image_of_mem _ ha)⟩

/-- The scalar trace expansions on one common signed interval around a compact
set of positive penalties. The derivative bounds use the operator norm of the
full m-th derivative in both penalties and h, for every fixed order m. -/
theorem compact_signed_trace_expansions {g k : ℝ} {K : Set (ℝ × ℝ)}
    (hg : 0 < g) (hk : 0 < k) (hK : IsCompact K) (hpos : K ⊆ Ioi 0 ×ˢ Ioi 0) :
    ∃ (Rₓ Rᵧ : (ℝ × ℝ) × ℝ → ℝ) (U : Set (ℝ × ℝ)) (h₀ c : ℝ),
      IsOpen U ∧ K ⊆ U ∧ U ⊆ Ioi 0 ×ˢ Ioi 0 ∧ 0 < h₀ ∧ 0 < c ∧
      (∀ p ∈ K, c ≤ signedTraceSlope g k g p.1 p ∧ c ≤ signedTraceSlope g k k p.2 p) ∧
      (∀ a ∈ U ×ˢ Icc (-h₀) h₀, SignedTraceExpansionAt g k (signedEdgeDisplacement g k) Rₓ Rᵧ a) ∧
      ∀ m : ℕ, ∃ M : ℝ, ∀ a ∈ K ×ˢ Icc (-h₀) h₀,
        ‖iteratedFDeriv ℝ m Rₓ a‖ ≤ M ∧ ‖iteratedFDeriv ℝ m Rᵧ a‖ ≤ M := by
  obtain ⟨X,Y,hlocal⟩ := exists_common_trace_remainders hg hk
  let A := {a : Z | SignedTraceExpansionAt g k (signedEdgeDisplacement g k) X Y a}
  have haxis : K ×ˢ ({0} : Set ℝ) ⊆ interior A := by
    rintro ⟨p,h⟩ ⟨hp,hh⟩
    obtain rfl : h = 0 := hh
    exact mem_interior_iff_mem_nhds.mpr (hlocal p (hpos hp))
  obtain ⟨U,V,hu,hv,hku,hz,huv⟩ := generalized_tube_lemma hK isCompact_singleton isOpen_interior haxis
  obtain ⟨d,hd,hdV⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds (hz (mem_singleton (0 : ℝ))))
  let h₀ := d/2
  have h₀pos : 0 < h₀ := half_pos hd
  have hIV : Icc (-h₀) h₀ ⊆ V := by
    intro h hh
    apply hdV
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact (abs_le.mpr hh).trans_lt (half_lt_self hd)
  let U' := U ∩ (Ioi 0 ×ˢ Ioi 0)
  have hKU' : K ⊆ U' := fun p hp ↦ ⟨hku hp,hpos hp⟩
  have hstrip {a : Z} (ha : a ∈ U' ×ˢ Icc (-h₀) h₀) : a ∈ A :=
    interior_subset (huv ⟨ha.1.1,hIV ha.2⟩)
  obtain ⟨c,hc,hslopes⟩ := compact_signed_trace_slope_lower_bound hg hk hK hpos
  refine ⟨X,Y,U',h₀,c,hu.inter (isOpen_Ioi.prod isOpen_Ioi),hKU',inter_subset_right,
    h₀pos,hc,hslopes,fun _ ha ↦ hstrip ha,?_⟩
  intro m
  have hcomp := hK.prod (isCompact_Icc (a := -h₀) (b := h₀))
  have hexp {a : Z} (ha : a ∈ K ×ˢ Icc (-h₀) h₀) :
      SignedTraceExpansionAt g k (signedEdgeDisplacement g k) X Y a :=
    hstrip ⟨hKU' ha.1,ha.2⟩
  obtain ⟨Mx,hx⟩ := compact_derivative_bound hcomp (fun a ha ↦ (hexp ha).analytic_rx) m
  obtain ⟨My,hy⟩ := compact_derivative_bound hcomp (fun a ha ↦ (hexp ha).analytic_ry) m
  exact ⟨max Mx My,fun a ha ↦ ⟨(hx a ha).trans (le_max_left _ _),(hy a ha).trans (le_max_right _ _)⟩⟩

end Papers.arxiv_2612_50207.SphericalDesign
