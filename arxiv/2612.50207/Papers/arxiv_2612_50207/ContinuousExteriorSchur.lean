/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.OutlierSchurSimpleZero
public import Papers.arxiv_2612_50207.ExteriorScalarInverse
import Mathlib.Tactic

/-! # Joint continuity on the exterior branch -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Set Filter Matrix
open scoped Topology

/-- The exterior coordinate varies continuously when the penalties and the spectral level vary
together. Two fixed coordinates bracketing the solution still bracket it at nearby parameters. -/
theorem exteriorScalarInverse_joint_continuousAt {g k : ℝ} {z : ℝ × ℝ} {t : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < z.1) (hy : 0 < z.2)
    (ht : (candidateEdgeValues g k z).1 < t) :
    ContinuousAt (fun q : (ℝ × ℝ) × ℝ ↦ exteriorScalarInverse g k q.1 q.2) (z,t) := by
  let W (q : (ℝ × ℝ) × ℝ) := exteriorScalarInverse g k q.1 q.2
  let S (q : (ℝ × ℝ) × ℝ) := stationaryPoint g k q.1
  let T (q : (ℝ × ℝ) × ℝ) (u : ℝ) := scalarSpectral g k q.1.1 q.1.2 u
  have cx : ContinuousAt (fun q : (ℝ × ℝ) × ℝ ↦ q.1.1) (z,t) := by fun_prop
  have cy : ContinuousAt (fun q : (ℝ × ℝ) × ℝ ↦ q.1.2) (z,t) := by fun_prop
  have ct : ContinuousAt (Prod.snd : (ℝ × ℝ) × ℝ → ℝ) (z,t) := continuousAt_snd
  have ce : ContinuousAt (fun q : (ℝ × ℝ) × ℝ ↦ (candidateEdgeValues g k q.1).1) (z,t) :=
    ((candidateEdgeValues_analyticOnNhd hg hk z ⟨hx,hy⟩).continuousAt.fst).comp_of_eq
      (f := (Prod.fst : (ℝ × ℝ) × ℝ → ℝ × ℝ)) (x := (z,t)) continuousAt_fst rfl
  have cS : ContinuousAt S (z,t) :=
    (stationaryPoint_analyticOnNhd hg hk z ⟨hx,hy⟩).continuousAt.comp_of_eq
      (f := (Prod.fst : (ℝ × ℝ) × ℝ → ℝ × ℝ)) (x := (z,t)) continuousAt_fst rfl
  have cT (u : ℝ) (hu : 0 < u) : ContinuousAt (fun q ↦ T q u) (z,t) :=
    (scalarSpectral_joint_analyticAt hg hk hx hy hu).continuousAt.comp₂_of_eq
      (g := (Prod.fst : (ℝ × ℝ) × ℝ → ℝ × ℝ)) (h := fun _ ↦ u) (x := (z,t))
      continuousAt_fst continuousAt_const rfl
  have near := ((cx.tendsto.eventually_const_lt hx).and (cy.tendsto.eventually_const_lt hy)).and
    (ce.eventually_lt ct ht)
  obtain ⟨hw,heq⟩ := exteriorScalarInverse_spec hg hk hx hy ht
  have anti := exterior_strictAntiOn hg hk hx hy
  change Tendsto W _ _
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨l,hl,hlw⟩ := exists_between (max_lt hw.1 ha)
    have hl₀ := (le_max_left _ _).trans_lt hl
    have hlS := hlw.trans hw.2
    have hlt : t < T (z,t) l := heq.symm.trans_lt (anti ⟨hl₀,hlS⟩ hw hlw)
    filter_upwards [near,cS.tendsto.eventually_const_lt hlS,ct.eventually_lt (cT l hl₀) hlt]
      with q hq hlS' hlt'
    obtain ⟨hw',heq'⟩ := exteriorScalarInverse_spec hg hk hq.1.1 hq.1.2 hq.2
    apply ((le_max_right _ _).trans_lt hl).trans
    apply lt_of_not_ge
    intro hle
    exact hlt'.not_ge (((exterior_strictAntiOn hg hk hq.1.1 hq.1.2).antitoneOn
      hw' ⟨hl₀,hlS'⟩ hle).trans_eq heq')
  · intro b hb
    obtain ⟨u,hwu,hu⟩ := exists_between (lt_min hb hw.2)
    have hu₀ := hw.1.trans hwu
    have huS := hu.trans_le (min_le_right _ _)
    have hlt : T (z,t) u < t := (anti hw ⟨hu₀,huS⟩ hwu).trans_eq heq
    filter_upwards [near,cS.tendsto.eventually_const_lt huS,(cT u hu₀).eventually_lt ct hlt]
      with q hq huS' hlt'
    obtain ⟨hw',heq'⟩ := exteriorScalarInverse_spec hg hk hq.1.1 hq.1.2 hq.2
    apply lt_trans _ (hu.trans_le (min_le_left _ _))
    apply lt_of_not_ge
    intro hle
    exact hlt'.not_ge (heq'.symm.trans_le ((exterior_strictAntiOn hg hk hq.1.1 hq.1.2).antitoneOn
      ⟨hu₀,huS'⟩ hw' hle))

/-- Both exterior marginal traces are continuous in the penalties and the spectral level. -/
theorem exteriorTracePair_joint_continuousAt {g k : ℝ} {z : ℝ × ℝ} {t : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < z.1) (hy : 0 < z.2)
    (ht : (candidateEdgeValues g k z).1 < t) :
    ContinuousAt (fun q : (ℝ × ℝ) × ℝ ↦ exteriorTracePair g k q.1.1 q.1.2 q.2) (z,t) := by
  let W (q : (ℝ × ℝ) × ℝ) := exteriorScalarInverse g k q.1 q.2
  have cW : ContinuousAt W (z,t) := exteriorScalarInverse_joint_continuousAt hg hk hx hy ht
  have hw : 0 < W (z,t) := (exteriorScalarInverse_spec hg hk hx hy ht).1.1
  have ht₀ : t ≠ 0 := ((candidateEdgeValues_spec hg hk hx hy).1.1.trans ht).ne'
  have ct : ContinuousAt (fun q : (ℝ × ℝ) × ℝ ↦ q.2) (z,t) := continuousAt_snd
  have cx : ContinuousAt (fun q : (ℝ × ℝ) × ℝ ↦ q.1.1) (z,t) := by fun_prop
  have cy : ContinuousAt (fun q : (ℝ × ℝ) × ℝ ↦ q.1.2) (z,t) := by fun_prop
  have cx' := (scalarXi_joint_analyticAt hg hx hw.le).continuousAt.comp₂_of_eq
    (g := fun q : (ℝ × ℝ) × ℝ ↦ q.1.1) (h := W) (x := (z,t)) cx cW rfl
  have cy' := (scalarXi_joint_analyticAt hk hy hw.le).continuousAt.comp₂_of_eq
    (g := fun q : (ℝ × ℝ) × ℝ ↦ q.1.2) (h := W) (x := (z,t)) cy cW rfl
  change ContinuousAt (fun q ↦ (scalarXi g q.1.1 (W q) / q.2,scalarXi k q.1.2 (W q) / q.2)) (z,t)
  exact (cx'.div ct ht₀).prodMk (cy'.div ct ht₀)

/-- The exterior signal Schur matrix is jointly continuous in both positive penalties and
the spectral level, everywhere strictly above the candidate edge. -/
theorem outlierSignalSchur_joint_continuousAt {g k ρ : ℝ} {z : ℝ × ℝ} {t : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < z.1) (hy : 0 < z.2)
    (ht : (candidateEdgeValues g k z).1 < t) :
    ContinuousAt (fun q : (ℝ × ℝ) × ℝ ↦ outlierSignalSchur g k q.1.1 q.1.2 ρ q.2) (z,t) := by
  let W (q : (ℝ × ℝ) × ℝ) := exteriorScalarInverse g k q.1 q.2
  let Z (q : (ℝ × ℝ) × ℝ) := exteriorTracePair g k q.1.1 q.1.2 q.2
  have cW : ContinuousAt W (z,t) := exteriorScalarInverse_joint_continuousAt hg hk hx hy ht
  have cZ : ContinuousAt Z (z,t) := exteriorTracePair_joint_continuousAt hg hk hx hy ht
  have hu : (Z (z,t)).1 ≠ 0 := (exteriorTracePair_dyson_spec hg hk hx hy ht).1.ne'
  have hv : (Z (z,t)).2 ≠ 0 := (exteriorTracePair_dyson_spec hg hk hx hy ht).2.1.ne'
  have ca : ContinuousAt (fun q ↦ g / (Z q).1) (z,t) := continuousAt_const.div cZ.fst hu
  have cd : ContinuousAt (fun q ↦ k / (Z q).2) (z,t) := continuousAt_const.div cZ.snd hv
  let b (q : (ℝ × ℝ) × ℝ) := -ρ * W q / ((Z q).1 * (Z q).2)
  have cb : ContinuousAt b (z,t) :=
    (continuousAt_const.mul cW).div (cZ.fst.mul cZ.snd) (mul_ne_zero hu hv)
  change ContinuousAt (fun q ↦ (!![g/(Z q).1,b q; b q,k/(Z q).2] : Matrix (Fin 2) (Fin 2) ℝ)) (z,t)
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · exact ca
  · exact cb
  · exact cb
  · exact cd

end Papers.arxiv_2612_50207.SphericalDesign
