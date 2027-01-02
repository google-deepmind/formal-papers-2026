/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CandidateEdgeMinimum
public import Papers.arxiv_2612_50207.CompanionHatCriticalPoint
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic

/-! # The Dyson edge and the one-view ridge hat endpoint -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Set SphericalPath
open scoped Topology

private theorem hatFactor_eq {g x w : ℝ} (hg : 0 < g) (hx : 0 < x) (hw : 0 < w) :
    scalarXi g x w / (1+scalarXi g x w) = (w+z g x w)/(1+w) := by
  have h := scalarXi_spec hg hx hw.le
  apply (div_eq_div_iff (by linarith only [h.1] : 1+scalarXi g x w ≠ 0) (by positivity)).mpr
  have he := (div_eq_iff (by linarith only [h.1] : 1+scalarXi g x w ≠ 0)).mp h.2.2
  linarith only [he]

private theorem sq_as_hatFactors {g k x y w : ℝ} (hg : 0 < g) (hx : 0 < x) (hw : 0 < w) :
    scalarSpectralSq g k x y w =
      (scalarXi g x w/(1+scalarXi g x w))*((w+z k y w)/w) := by
  rw [hatFactor_eq hg hx hw]
  unfold scalarSpectralSq
  rw [div_mul_div_comm, mul_comm (1+w) w]

private theorem oneView_ratio_ge {k y w : ℝ} (hk : 0 < k) (hy : 0 < y) (hw : 0 < w) :
    companionHatEdge k y ≤ (w+z k y w)/w := by
  let a := Real.sqrt k
  let Z := z k y w
  have ha : 0 < a := Real.sqrt_pos.mpr hk
  have he : y*(w+Z) = (k-Z)*(1-Z) := (scalar_root_spec hk hy hw.le).2.2
  have hk' : k = a^2 := (Real.sq_sqrt hk.le).symm
  rw [hk'] at he
  change (1+a)^2 / ((1+a)^2+y) ≤ (w+Z)/w
  apply (div_le_div_iff₀ (by positivity) hw).mpr
  nlinarith only [he, sq_nonneg (Z+a)]

private theorem oneView_trial {k y : ℝ} (hk : 0 < k) (hy : 0 < y) :
    let a := Real.sqrt k
    let w := a*(1+(1+a)^2/y)
    0 < w ∧ (w+z k y w)/w = companionHatEdge k y ∧ z k y w = -a := by
  intro a w
  have ha : 0 < a := Real.sqrt_pos.mpr hk
  have hw : 0 < w := by dsimp [w]; positivity
  have hw' : y*w = a*((1+a)^2+y) := by dsimp [w]; field_simp; ring
  let Z := z k y w
  have he : y*(w+Z) = (k-Z)*(1-Z) := (scalar_root_spec hk hy hw.le).2.2
  have hZ : Z < 1 := (lt_min_iff.mp (scalar_root_spec hk hy hw.le).2.1).1
  have hk' : k = a^2 := (Real.sq_sqrt hk.le).symm
  rw [hk'] at he
  have hprod : (Z+a)*(Z-(1+a^2+y+a))=0 := by nlinarith only [hw',he]
  have hz : Z = -a := by
    rcases mul_eq_zero.mp hprod with h | h
    · linarith
    · linarith only [h,hZ,sq_nonneg a,ha,hy]
  refine ⟨hw, ?_, hz⟩
  change (w+Z)/w = (1+a)^2/((1+a)^2+y)
  rw [hz]
  apply (div_eq_div_iff hw.ne' (by positivity)).mpr
  linarith only [hw']

private theorem deriv_sq_pos_at_oneView_min {g k x y w : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) (hw : 0 < w)
    (he : (w+z k y w)/w = companionHatEdge k y) :
    0 < deriv (scalarSpectralSq g k x y) w := by
  let H := companionHatEdge k y
  let A (v : ℝ) := scalarXi g x v / (1+scalarXi g x v)
  let q := scalarSpectralSq g k x y
  have hH : 0 < H := by dsimp [H,companionHatEdge]; positivity
  have hmin : IsLocalMin (fun v ↦ q v - A v*H) w := by
    have hw₀ : q w - A w*H = 0 := by change scalarSpectralSq g k x y w - A w*H = 0; rw [sq_as_hatFactors hg hx hw, he]; exact sub_self _
    filter_upwards [lt_mem_nhds hw] with v hv
    change q w - A w*H ≤ q v - A v*H
    rw [hw₀]
    have hav := (scalarXi_spec hg hx hv.le).1
    have ha : 0 ≤ A v := by dsimp [A]; positivity
    have hle := mul_le_mul_of_nonneg_left (oneView_ratio_ge hk hy hv) ha
    simpa only [q,A,sub_nonneg, sq_as_hatFactors hg hx hv] using hle
  have ha := (scalarXi_spec hg hx hw.le).1
  have hxi := scalarXi_hasDerivAt hg hx hw.le
  let d := 1 / Real.sqrt ((1+g+x)^2-4*g+4*x*w)
  have hd : 0 < d := one_div_pos.mpr (Real.sqrt_pos.mpr (scalar_root_spec hg hx hw.le).1)
  have hdA : HasDerivAt A (d/(1+scalarXi g x w)^2) w := by
    convert hxi.fun_div (hxi.const_add 1) (by linarith only [ha]) using 1
    dsimp only [d]
    ring
  have hdq : DifferentiableAt ℝ q w := (scalarSpectralSq_analyticAt hg hk hx hy hw).differentiableAt
  have hzero := hmin.deriv_eq_zero
  have hder : HasDerivAt (fun v ↦ q v - A v*H)
      (deriv q w - d/(1+scalarXi g x w)^2*H) w := hdq.hasDerivAt.sub (hdA.mul_const H)
  rw [hder.deriv] at hzero
  change 0 < deriv q w
  have hpos : 0 < d/(1+scalarXi g x w)^2 * H := by positivity
  linarith only [hzero,hpos]

/-- The two-view Dyson edge lies strictly between zero and the square root of the
upper endpoint of the one-view ridge hat law. -/
theorem candidateEdge_mem_companionHatInterval {g k x y : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) :
    (candidateEdgeValues g k (x,y)).1 ∈ Ioo 0 (Real.sqrt (companionHatEdge k y)) := by
  let a := Real.sqrt k
  let w := a*(1+(1+a)^2/y)
  obtain ⟨hw,hv,_⟩ := oneView_trial hk hy
  have hH : 0 < companionHatEdge k y := by dsimp [companionHatEdge]; positivity
  have ha := (scalarXi_spec hg hx hw.le).1
  have hA : scalarXi g x w/(1+scalarXi g x w) < 1 := by
    apply (div_lt_one (by linarith only [ha])).mpr
    linarith
  have he : 0 < (candidateEdgeValues g k (x,y)).1 :=
    (scalar_dyson_solution hg hk hx hy (stationaryPoint_spec hg hk hx hy).1).1
  refine ⟨he, (Real.lt_sqrt he.le).mpr ?_⟩
  apply (candidateEdge_sq_le_scalarSpectralSq hg hk hx hy hw).trans_lt
  rw [sq_as_hatFactors hg hx hw, hv]
  simpa only [one_mul] using mul_lt_mul_of_pos_right hA hH

/-- The first boundary trace is an admissible trial for the companion-law equation
at the Dyson edge. The inequality at the first pole is strict. -/
theorem candidateEdge_firstTrace_before_companionPole {g k x y : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) :
    let E := candidateEdgeValues g k (x,y)
    E.2.1 ∈ Ioo 0 (E.1/(companionHatEdge k y-E.1^2)) := by
  intro E
  let w := stationaryPoint g k (x,y)
  let A := scalarXi g x w
  let R := (w+z k y w)/w
  let H := companionHatEdge k y
  have hs := stationaryPoint_spec (p := (x,y)) hg hk hx hy
  have ha : 0 < A := (scalarXi_spec hg hx hs.1.le).1
  have hR : H < R := by
    apply (oneView_ratio_ge hk hy hs.1).lt_of_ne
    intro h
    exact (deriv_sq_pos_at_oneView_min hg hk hx hy hs.1 h.symm).ne' hs.2
  have hE := candidateEdge_mem_companionHatInterval hg hk hx hy
  have he : E.1^2 = scalarSpectralSq g k x y w := Real.sq_sqrt
    (Real.sqrt_pos.mp (scalar_dyson_solution hg hk hx hy hs.1).1).le
  have he' : E.1^2 = A/(1+A)*R := he.trans (sq_as_hatFactors hg hx hs.1)
  have hden : 0 < H-E.1^2 := sub_pos.mpr ((Real.lt_sqrt hE.1.le).mp hE.2)
  change A/E.1 ∈ Ioo 0 (E.1/(H-E.1^2))
  refine ⟨div_pos ha hE.1, (div_lt_div_iff₀ hE.1 hden).mpr ?_⟩
  have hprod : E.1^2*(1+A) = A*R := by rw [he']; field_simp [show 1+A ≠ 0 by linarith]
  nlinarith only [hprod, mul_lt_mul_of_pos_left hR ha]

/-- At the stationary Dyson edge the second marginal quadratic root remains on
the upper branch of the one-view companion transform. -/
theorem stationaryPoint_secondMarginal_gt_neg_sqrt {g k x y : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) :
    -Real.sqrt k < z k y (stationaryPoint g k (x,y)) := by
  let a := Real.sqrt k
  let w := a*(1+(1+a)^2/y)
  let v := stationaryPoint g k (x,y)
  obtain ⟨hw,he,hz⟩ := oneView_trial hk hy
  have hder := deriv_sq_pos_at_oneView_min hg hk hx hy hw he
  obtain ⟨e,hemin,hbefore,_⟩ := exists_stationary_deriv_sign hg hk hx hy
  have heq : v = e := hemin.csInf_eq
  have hvw : v < w := by
    rw [heq]
    rcases lt_trichotomy e w with h | h | h
    · exact h
    · have hzero : deriv (scalarSpectralSq g k x y) w = 0 := by rw [← h]; exact hemin.1.2
      exact (hder.ne' hzero).elim
    · exact ((hbefore w ⟨hw,h⟩).not_gt hder).elim
  have hv₀ : 0 < v := (stationaryPoint_spec hg hk hx hy).1
  have hd : (1+k+y)^2-4*k+4*y*v < (1+k+y)^2-4*k+4*y*w := by
    nlinarith only [mul_pos hy (sub_pos.mpr hvw)]
  have hrt := Real.sqrt_lt_sqrt (scalar_root_spec hk hy hv₀.le).1.le hd
  calc
    -Real.sqrt k = z k y w := hz.symm
    _ < z k y v := by unfold z; linarith only [hrt]

end Papers.arxiv_2612_50207.SphericalDesign
