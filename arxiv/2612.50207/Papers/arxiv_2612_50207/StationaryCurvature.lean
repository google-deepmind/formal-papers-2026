/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FirstStationary
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! # Positive curvature of the scalar ridge edge -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open SphericalPath Filter Set
open scoped Topology

-- q = Aₓ Aᵧ/s. The weight is the logarithmic derivative of A with respect to s.
/-- Scale factor in the edge equation. -/
noncomputable def scale (w : ℝ) := w/(1+w)
/-- Normalized marginal factor in the spectral function. -/
noncomputable def factor (g l w : ℝ) := (w+z g l w)/(1+w)
/-- Ratio of the diagonal stability term to the squared marginal factor. -/
noncomputable def diagRatio (g l w : ℝ) := (g-(z g l w)^2)/(1-z g l w)^2
/-- Weight of one view in the stationary point calculation. -/
noncomputable def weight (g l w : ℝ) := scale w/(scale w+diagRatio g l w)

theorem scale_derivative {w : ℝ} (hw : 0 < w) :
    HasDerivAt scale (1/(1+w)^2) w := by
  have hd := (hasDerivAt_id w).fun_div ((hasDerivAt_id w).const_add 1)
    (show 1+w ≠ 0 by positivity)
  apply hd.congr_deriv
  dsimp
  ring

theorem z_derivative {g l w : ℝ} (hl : 0 < l) (hg : 0 < g) (hw : 0 < w) :
    HasDerivAt (z g l) (-l/Real.sqrt ((1+g+l)^2-4*g+4*l*w)) w := by
  have hd := ((scalarXi_hasDerivAt hg hl hw.le).const_mul l).const_sub g
  apply (hd.congr_of_eventuallyEq ?_).congr_deriv
  · ring
  · filter_upwards with a
    dsimp [scalarXi]
    field_simp
    ring

theorem marginal {g l w : ℝ} (hg : 0 < g) (hl : 0 < l) (hw : 0 < w) :
    0 < factor g l w ∧ 0 < scale w+diagRatio g l w ∧ 0 < weight g l w ∧
    HasDerivAt (factor g l) (factor g l w*weight g l w/(w*(1+w))) w := by
  let Z := z g l w
  let D := Real.sqrt ((1+g+l)^2-4*g+4*l*w)
  obtain ⟨hΔ,hz,hroot⟩ := scalar_root_spec hg hl hw.le
  have hD : 0 < D := Real.sqrt_pos.mpr hΔ
  have hden : 0 < 1-Z := sub_pos.mpr (lt_min_iff.mp hz).1
  have hplus : 0 < w+Z := by
    obtain ⟨hp,hxi,_⟩ := scalarXi_spec hg hl hw.le
    rw [hxi] at hp
    exact (div_pos_iff_of_pos_right hden).mp hp
  have hsum : 0 < 1+w := by positivity
  have hzD : D = 1+g+l-2*Z := by dsimp [Z,z,D]; ring
  change l*(w+Z) = (g-Z)*(1-Z) at hroot
  have hprod : (w+Z)*D = w*(1-Z)^2+(1+w)*(g-Z^2) := by
    rw [hzD]
    linear_combination hroot
  have hnum : (1-Z)*D - (1+w)*l = (1-Z)^2 := by
    rw [hzD]
    linear_combination -hroot
  have hsc : scale w+diagRatio g l w =
      (w+Z)*D/((1+w)*(1-Z)^2) := by
    change w/(1+w)+(g-Z^2)/(1-Z)^2 = _
    rw [hprod]
    field_simp
  have hsd : 0 < scale w+diagRatio g l w := hsc ▸ div_pos (mul_pos hplus hD) (by positivity)
  have hE : weight g l w = w*(1-Z)^2/((w+Z)*D) := by
    unfold weight
    rw [hsc]
    unfold scale
    field_simp
  refine ⟨div_pos hplus hsum,hsd,div_pos (div_pos hw hsum) hsd,?_⟩
  have hd := ((hasDerivAt_id w).fun_add (z_derivative hl hg hw)).fun_div
    ((hasDerivAt_id w).const_add 1) hsum.ne'
  apply hd.congr_deriv
  change ((1+-l/D)*(1+w)-(w+Z)*1)/(1+w)^2 = ((w+Z)/(1+w))*weight g l w/(w*(1+w))
  rw [hE]
  field_simp
  linear_combination hnum

theorem factorization (g k x y w : ℝ) (hw : 0 < w) :
    scalarSpectralSq g k x y w = factor g x w*factor k y w/scale w := by
  unfold scalarSpectralSq factor scale
  field_simp

theorem q_derivative {g k x y w : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hx : 0 < x) (hy : 0 < y) (hw : 0 < w) :
    HasDerivAt (scalarSpectralSq g k x y)
      (scalarSpectralSq g k x y w/(w*(1+w)) * (weight g x w+weight k y w-1)) w := by
  obtain ⟨_,_,_,dx⟩ := marginal hg hx hw
  obtain ⟨_,_,_,dy⟩ := marginal hk hy hw
  have hs : 0 < scale w := div_pos hw (by positivity)
  have hd := (dx.fun_mul dy).fun_div (scale_derivative hw) hs.ne'
  apply (hd.congr_of_eventuallyEq ?_).congr_deriv
  · rw [factorization _ _ _ _ _ hw]
    unfold scale
    field_simp
  · filter_upwards [lt_mem_nhds hw] with a ha
    exact factorization g k x y a ha

-- At a point where the weight is below one, d=(g−z²)/(1−z)² is positive.
-- Its derivative is negative, so s/(s+d) is strictly increasing there.
theorem weight_derivative_pos {g l w : ℝ} (hg : 0 < g) (hl : 0 < l)
    (hw : 0 < w) (hsmall : weight g l w < 1) :
    ∃ p > 0, HasDerivAt (weight g l) p w := by
  let Z := z g l w
  let dz := -l/Real.sqrt ((1+g+l)^2-4*g+4*l*w)
  have hz' : HasDerivAt (z g l) dz w := z_derivative hl hg hw
  obtain ⟨hΔ,hz,_⟩ := scalar_root_spec hg hl hw.le
  have h₁ : 0 < 1-Z := sub_pos.mpr (lt_min_iff.mp hz).1
  have h₂ : 0 < g-Z := sub_pos.mpr (lt_min_iff.mp hz).2
  have hdZ : dz < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hl) (Real.sqrt_pos.mpr hΔ)
  have hsd := (marginal hg hl hw).2.1
  have hdpos : 0 < diagRatio g l w := by
    have h := (div_lt_one hsd).mp hsmall
    linarith only [h]
  let dd := 2*(g-Z)*dz/(1-Z)^3
  have hd : HasDerivAt (diagRatio g l) dd w := by
    have h := ((hz'.fun_pow 2).const_sub g).fun_div (((hz'.const_sub 1).fun_pow 2))
      (pow_ne_zero 2 h₁.ne')
    apply h.congr_deriv
    change ((-(2*Z^(2-1)*dz))*(1-Z)^2-(g-Z^2)*(2*(1-Z)^(2-1)*(-dz)))/((1-Z)^2)^2 = _
    unfold dd
    field_simp
    ring
  have hdd : dd < 0 := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hdZ)
    (pow_pos h₁ _)
  have hs := scale_derivative hw
  let ds := 1/(1+w)^2
  have hds : 0 < ds := by dsimp [ds]; positivity
  have hs₀ : 0 < scale w := div_pos hw (by positivity)
  refine ⟨(ds*diagRatio g l w - scale w*dd)/(scale w+diagRatio g l w)^2,?_,?_⟩
  · apply div_pos _ (sq_pos_of_pos hsd)
    exact sub_pos.mpr ((mul_neg_of_pos_of_neg hs₀ hdd).trans (mul_pos hds hdpos))
  · apply (hs.fun_div (hs.fun_add hd) hsd.ne').congr_deriv
    dsimp only [ds]
    ring

/-- Every positive stationary point of the manuscript's q has strictly positive
second derivative, for all positive aspect ratios and ridge penalties. -/
theorem scalarSpectralSq_curvature_pos {g k x y w : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hx : 0 < x) (hy : 0 < y) (hw : 0 < w) (hstat : deriv (scalarSpectralSq g k x y) w = 0) :
    0 < deriv (deriv (scalarSpectralSq g k x y)) w := by
  let q := scalarSpectralSq g k x y
  have hq := q_derivative hg hk hx hy hw
  have hp : 0 < q w := Real.sqrt_pos.mp (scalar_dyson_solution hg hk hx hy hw).1
  have hbase : 0 < q w/(w*(1+w)) := div_pos hp (by positivity)
  have he : weight g x w+weight k y w-1 = 0 := by
    exact (mul_eq_zero.mp (hq.deriv.symm.trans hstat)).resolve_left hbase.ne'
  have h₁ := (marginal hg hx hw).2.2.1
  have h₂ := (marginal hk hy hw).2.2.1
  obtain ⟨p,hp',dp⟩ := weight_derivative_pos hg hx hw (by linarith only [he,h₂])
  obtain ⟨r,hr',dr⟩ := weight_derivative_pos hk hy hw (by linarith only [he,h₁])
  have hdiff : DifferentiableAt ℝ (fun a ↦ q a/(a*(1+a))) w := by
    have hq' : DifferentiableAt ℝ q w := hq.differentiableAt
    fun_prop (disch := positivity)
  have h := hdiff.hasDerivAt.fun_mul ((dp.fun_add dr).sub_const 1)
  have heq : deriv q =ᶠ[𝓝 w] (fun a ↦ q a/(a*(1+a))*(weight g x a+weight k y a-1)) := by
    filter_upwards [lt_mem_nhds hw] with a ha
    exact (q_derivative hg hk hx hy ha).deriv
  rw [(h.congr_of_eventuallyEq heq).deriv]
  rw [he,mul_zero,zero_add]
  exact mul_pos hbase (add_pos hp' hr')

/-- At a stationary point the spectral parameter t=√q has curvature q″/(2t)>0. -/
theorem scalarSpectral_stationary_curvature {g k x y w : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hx : 0 < x) (hy : 0 < y) (hw : 0 < w) (hstat : deriv (scalarSpectralSq g k x y) w = 0) :
    let t := scalarSpectral g k x y
    let q := scalarSpectralSq g k x y
    deriv (deriv t) w = deriv (deriv q) w/(2*t w) ∧ 0 < deriv (deriv t) w := by
  intro t q
  have hc := scalarSpectralSq_curvature_pos hg hk hx hy hw hstat
  have hd : DifferentiableAt ℝ (deriv q) w := differentiableAt_of_deriv_ne_zero hc.ne'
  have ht : 0 < t w := (scalar_dyson_solution hg hk hx hy hw).1
  have he : deriv t =ᶠ[𝓝 w] (fun a ↦ deriv q a/(2*t a)) := by
    filter_upwards [lt_mem_nhds hw] with a ha
    exact (scalarSpectral_hasDerivAt hg hk hx hy ha).deriv
  have h := hd.hasDerivAt.fun_div ((scalarSpectral_hasDerivAt hg hk hx hy hw).const_mul 2)
    (show 2*t w ≠ 0 by positivity)
  have heq := (h.congr_of_eventuallyEq he).deriv
  change deriv q w = 0 at hstat
  have hcurv : deriv (deriv t) w = deriv (deriv q) w/(2*t w) := by
    rw [heq]
    change (deriv (deriv q) w*(2*t w) - deriv q w*_)/(2*t w)^2 = _
    rw [hstat,zero_mul,sub_zero]
    field_simp
  exact ⟨hcurv,hcurv ▸ div_pos hc (by positivity)⟩

-- A small quadratic minorant makes the strict minimum explicit.
theorem strict_min_of_curvature {q : ℝ → ℝ} {w : ℝ} (hc : 0 < deriv (deriv q) w)
    (hz : deriv q w = 0) (hreg : ∀ᶠ a in 𝓝 w, DifferentiableAt ℝ q a) :
    ∀ᶠ a in 𝓝[≠] w, q w < q a := by
  let c := deriv (deriv q) w/4
  let f := fun a ↦ q a-c*(a-w)^2
  have df {a} (ha : DifferentiableAt ℝ q a) : HasDerivAt f (deriv q a-2*c*(a-w)) a := by
    apply (ha.hasDerivAt.fun_sub ((((hasDerivAt_id a).sub_const w).fun_pow 2).const_mul c)).congr_deriv
    dsimp
    ring
  have he : deriv f =ᶠ[𝓝 w] (fun a ↦ deriv q a-2*c*(a-w)) := hreg.mono fun _ h ↦ (df h).deriv
  have hd := (differentiableAt_of_deriv_ne_zero hc.ne').hasDerivAt.fun_sub
    (((hasDerivAt_id w).sub_const w).const_mul (2*c))
  have hdd := (hd.congr_of_eventuallyEq he).deriv
  have h₀ := df hreg.self_of_nhds
  have hmin : IsLocalMin f w := isLocalMin_of_deriv_deriv_pos
    (by rw [hdd]; dsimp [c]; linarith) (by rw [h₀.deriv,hz]; ring) h₀.continuousAt
  have hl : ∀ᶠ a in 𝓝 w, f w ≤ f a := hmin
  filter_upwards [mem_nhdsWithin_of_mem_nhds hl,self_mem_nhdsWithin] with a ha hne
  change a ≠ w at hne
  have hpos := mul_pos (show 0 < c by dsimp [c]; positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  dsimp only [f] at ha
  linarith only [ha,hpos]

/-- The first positive stationary point from the stability theorem is a strict,
nondegenerate local minimum of q, and is still the first loss of stability. -/
theorem exists_first_stationary_nondegenerate_min {g k x y : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) :
    let q := scalarSpectralSq g k x y
    ∃ e, IsLeast {w | 0 < w ∧ deriv q w = 0} e ∧
      IsLeast {w | 0 < w ∧ ¬(branchStability g k x y w).PosDef} e ∧
      0 < deriv (deriv q) e ∧ (∀ᶠ a in 𝓝[≠] e, q e < q a) := by
  intro q
  obtain ⟨e,he,_,hJ⟩ := exists_first_stationary_stability hg hk hx hy
  have hc := scalarSpectralSq_curvature_pos hg hk hx hy he.1.1 he.1.2
  refine ⟨e,he,hJ,hc,strict_min_of_curvature hc he.1.2 ?_⟩
  filter_upwards [lt_mem_nhds he.1.1] with a ha
  exact (q_derivative hg hk hx hy ha).differentiableAt

end Papers.arxiv_2612_50207.SphericalDesign
