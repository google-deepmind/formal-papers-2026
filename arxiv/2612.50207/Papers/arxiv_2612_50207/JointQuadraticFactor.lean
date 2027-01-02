/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.AnalyticEdgeValues
public import Papers.arxiv_2612_50207.AnalyticSecant
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! # Joint quadratic factorization at the candidate bulk edge -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Set SphericalPath
open scoped Topology ContDiff

namespace EdgeExpansion

/-- Square root in the marginal solution of the Dyson equation. -/
noncomputable def rad (g l w : ℝ) := Real.sqrt ((1+g+l)^2 - 4*g + 4*l*w)
/-- Marginal factor in the numerator of the squared spectral function. -/
noncomputable def num (g l w : ℝ) := w + z g l w
/-- Derivative of the marginal numerator with respect to w. -/
noncomputable def slope (g l w : ℝ) := 1 - l / rad g l w
/-- Quadratic remainder coefficient for the marginal factor at increment s. -/
noncomputable def rem (g l w s : ℝ) :=
  (4*l / (rad g l (w+s) + rad g l w))^2 / (4 * rad g l w)

-- Rationalizing the increment of the radical removes division by s, even at zero.
private theorem num_expansion {g l w s : ℝ} (hg : 0 < g) (hl : 0 < l)
    (hw : 0 < w) (hs : 0 < w+s) :
    num g l (w+s) = num g l w + s*slope g l w + s^2*rem g l w s := by
  let d := rad g l w
  let a := rad g l (w+s)
  have hd : 0 < d := Real.sqrt_pos.mpr (scalar_root_spec hg hl hw.le).1
  have ha : 0 < a := Real.sqrt_pos.mpr (scalar_root_spec hg hl hs.le).1
  have sq : a^2-d^2 = 4*l*s := by
    dsimp only [a, d, rad]
    rw [Real.sq_sqrt (scalar_root_spec hg hl hs.le).1.le,
      Real.sq_sqrt (scalar_root_spec hg hl hw.le).1.le]
    ring
  have hδ : a-d = s * (4*l/(a+d)) := by
    field_simp [(add_pos ha hd).ne']
    linear_combination sq
  change w+s+(1+g+l-a)/2 =
    w+(1+g+l-d)/2 + s*(1-l/d) + s^2*((4*l/(a+d))^2/(4*d))
  rw [show s^2*((4*l/(a+d))^2/(4*d)) = (a-d)^2/(4*d) by rw [hδ]; ring]
  field_simp [hd.ne']
  nlinarith only [sq]

private theorem num_hasDerivAt {g l w : ℝ} (hg : 0 < g) (hl : 0 < l) (hw : 0 < w) :
    HasDerivAt (num g l) (slope g l w) w := by
  have h := (hasDerivAt_id w).fun_add
    (((scalarXi_hasDerivAt hg hl hw.le).const_mul l).const_sub g)
  apply (h.congr_of_eventuallyEq ?_).congr_deriv
  · dsimp [slope, rad]
    ring
  · filter_upwards with a
    dsimp [num, scalarXi]
    field_simp [hl.ne']
    ring

/-- Denominator of the squared spectral function. -/
def den (w : ℝ) := w*(1+w)

-- At a stationary point the linear coefficients of the numerator and q(w)*den agree.
private theorem stationary_linear {g k x y w : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) (hw : 0 < w)
    (hstat : deriv (scalarSpectralSq g k x y) w = 0) :
    slope g x w * num k y w + num g x w * slope k y w =
      scalarSpectralSq g k x y w * (1+2*w) := by
  have hq := (scalarSpectralSq_analyticAt hg hk hx hy hw).differentiableAt.hasDerivAt
  rw [hstat] at hq
  have hleft := (num_hasDerivAt hg hx hw).fun_mul (num_hasDerivAt hk hy hw)
  have hright := hq.fun_mul ((hasDerivAt_id w).fun_mul ((hasDerivAt_id w).const_add 1))
  have heq : (fun a ↦ num g x a * num k y a) =ᶠ[𝓝 w]
      (fun a ↦ scalarSpectralSq g k x y a * (a*(1+a))) := by
    filter_upwards [lt_mem_nhds hw] with a ha
    unfold scalarSpectralSq num
    exact (div_mul_cancel₀ _ (by positivity)).symm
  have h := hleft.unique (hright.congr_of_eventuallyEq heq)
  dsimp at h
  linarith only [h]

-- Multiplying the two marginal expansions and subtracting q(w)*den(w+s) leaves s²R.
/-- Quadratic remainder coefficient for the product of the marginal factors. -/
noncomputable def numeratorRemainder (g k x y w s : ℝ) :=
  num g x w * rem k y w s + num k y w * rem g x w s +
    (slope g x w + s*rem g x w s) * (slope k y w + s*rem k y w s) -
    scalarSpectralSq g k x y w

/-- Quadratic factor for the increment at a stationary point. -/
noncomputable def factorAt (g k x y w s : ℝ) :=
  numeratorRemainder g k x y w s /
    (den (w+s) * (scalarSpectral g k x y (w+s) + scalarSpectral g k x y w))

private theorem factorAt_identity {g k x y w s : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) (hw : 0 < w)
    (hs : 0 < w+s) (hstat : deriv (scalarSpectralSq g k x y) w = 0) :
    scalarSpectral g k x y (w+s) - scalarSpectral g k x y w =
      s^2 * factorAt g k x y w s := by
  let q := scalarSpectralSq g k x y
  let t := scalarSpectral g k x y
  have hpos {a : ℝ} (ha : 0 < a) : 0 < t a := (scalar_dyson_solution hg hk hx hy ha).1
  have hden {a : ℝ} (ha : 0 < a) : 0 < den a := mul_pos ha (by linarith)
  have hprod {a : ℝ} (ha : 0 < a) : q a * den a = num g x a * num k y a :=
    div_mul_cancel₀ _ (hden ha).ne'
  have hsq {a : ℝ} (ha : 0 < a) : t a ^ 2 = q a := Real.sq_sqrt (Real.sqrt_pos.mp (hpos ha)).le
  have hn : (q (w+s) - q w)*den (w+s) = s^2*numeratorRemainder g k x y w s := by
    rw [sub_mul, hprod hs, num_expansion hg hx hw hs, num_expansion hk hy hw hs]
    have h0 := hprod hw
    have h1 := stationary_linear hg hk hx hy hw hstat
    change _ = q w * (1+2*w) at h1
    dsimp only [den] at h0 ⊢
    unfold numeratorRemainder
    change _ = s^2 * (_ + _ + _ - q w)
    linear_combination -h0 + s*h1
  have hd := mul_pos (hden hs) (add_pos (hpos hs) (hpos hw))
  change t (w+s) - t w = s^2 * (_ / (den (w+s) * (t (w+s) + t w)))
  rw [← mul_div_assoc]
  apply (eq_div_iff hd.ne').2
  calc
    _ = (t (w+s)^2 - t w^2)*den (w+s) := by ring
    _ = _ := by rw [hsq hs, hsq hw]; exact hn

end EdgeExpansion

open EdgeExpansion

/-- The quadratic factor in the translated scalar coordinate s = w − wₑ(λ). -/
noncomputable def edgeQuadraticFactor (g k : ℝ) (z : (ℝ × ℝ) × ℝ) : ℝ :=
  factorAt g k z.1.1 z.1.2 (stationaryPoint g k z.1) z.2

/-- The identity holds on the positive scalar branch, including s = 0. -/
theorem edgeQuadraticFactor_identity {g k : ℝ} {p : ℝ × ℝ} {s : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2)
    (hs : 0 < stationaryPoint g k p + s) :
    scalarSpectral g k p.1 p.2 (stationaryPoint g k p + s) - (candidateEdgeValues g k p).1 =
      s^2 * edgeQuadraticFactor g k (p, s) := by
  obtain ⟨hw, hstat⟩ := stationaryPoint_spec hg hk hx hy
  exact factorAt_identity hg hk hx hy hw hs hstat

/-- The factor is jointly real analytic wherever both penalties and the translated
scalar coordinate wₑ(λ)+s are positive. In particular this includes (λ,0). -/
theorem edgeQuadraticFactor_analyticAt {g k : ℝ} {p : ℝ × ℝ} {s : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2)
    (hs : 0 < stationaryPoint g k p + s) :
    AnalyticAt ℝ (edgeQuadraticFactor g k) (p, s) := by
  let b := (p, s)
  let W (a : (ℝ × ℝ) × ℝ) := stationaryPoint g k a.1
  let V (a : (ℝ × ℝ) × ℝ) := W a + a.2
  have hW : ContDiffAt ℝ ω W b :=
    ContDiffAt.comp (f := Prod.fst) (g := stationaryPoint g k) b
      (stationaryPoint_analyticOnNhd hg hk p ⟨hx, hy⟩).contDiffAt contDiffAt_fst
  have hV : ContDiffAt ℝ ω V b := hW.add contDiffAt_snd
  have hw : 0 < W b := (stationaryPoint_spec hg hk hx hy).1
  have ht {f : (ℝ × ℝ) × ℝ → ℝ} (hf : ContDiffAt ℝ ω f b) (h : 0 < f b) :
      ContDiffAt ℝ ω (fun a ↦ scalarSpectral g k a.1.1 a.1.2 (f a)) b :=
    ((scalarSpectral_joint_analyticAt hg hk hx hy h).fun_comp_of_eq
      (show AnalyticAt ℝ (fun a : (ℝ × ℝ) × ℝ ↦ (a.1, f a)) b from
        (contDiffAt_fst.prodMk hf).analyticAt) rfl).contDiffAt
  have htW := ht hW hw
  have htV := ht hV hs
  have hq : ContDiffAt ℝ ω (fun a ↦ scalarSpectralSq g k a.1.1 a.1.2 (W a)) b :=
    ((scalarSpectralSq_joint_analyticAt hg hk hx hy hw).fun_comp_of_eq
      (show AnalyticAt ℝ (fun a : (ℝ × ℝ) × ℝ ↦ (a.1, W a)) b from
        (contDiffAt_fst.prodMk hW).analyticAt) rfl).contDiffAt
  have marginal {γ : ℝ} {l : (ℝ × ℝ) × ℝ → ℝ} (hγ : 0 < γ) (hl : 0 < l b)
      (hL : ContDiffAt ℝ ω l b) :
      ContDiffAt ℝ ω (fun a ↦ num γ (l a) (W a)) b ∧
      ContDiffAt ℝ ω (fun a ↦ slope γ (l a) (W a)) b ∧
      ContDiffAt ℝ ω (fun a ↦ rem γ (l a) (W a) a.2) b := by
    have hr {f : (ℝ × ℝ) × ℝ → ℝ} (hf : ContDiffAt ℝ ω f b) (h : 0 < f b) :
        ContDiffAt ℝ ω (fun a ↦ rad γ (l a) (f a)) b := by
      have hD := (scalar_root_spec hγ hl h.le).1
      unfold rad
      fun_prop (disch := exact hD.ne')
    have hrW := hr hW hw
    have hrV := hr hV hs
    have hd : 0 < rad γ (l b) (W b) := Real.sqrt_pos.mpr (scalar_root_spec hγ hl hw.le).1
    have ha : 0 < rad γ (l b) (V b) := Real.sqrt_pos.mpr (scalar_root_spec hγ hl hs.le).1
    refine ⟨?_, ?_, ?_⟩
    · change ContDiffAt ℝ ω (fun a ↦ W a + ((1+γ+l a) - rad γ (l a) (W a))/2) b
      fun_prop
    · unfold EdgeExpansion.slope
      fun_prop (disch := positivity)
    · change ContDiffAt ℝ ω (fun a ↦
        (4*l a/(rad γ (l a) (V a)+rad γ (l a) (W a)))^2/(4*rad γ (l a) (W a))) b
      fun_prop (disch := positivity)
  obtain ⟨hnx, hlx, hrx⟩ := marginal (l := fun a ↦ a.1.1) hg hx (by fun_prop)
  obtain ⟨hny, hly, hry⟩ := marginal (l := fun a ↦ a.1.2) hk hy (by fun_prop)
  have hn : ContDiffAt ℝ ω (fun a ↦ numeratorRemainder g k a.1.1 a.1.2 (W a) a.2) b := by
    unfold numeratorRemainder
    fun_prop
  have hposW := (scalar_dyson_solution hg hk hx hy hw).1
  have hposV := (scalar_dyson_solution hg hk hx hy hs).1
  have hden : den (V b) * (scalarSpectral g k p.1 p.2 (V b) +
      scalarSpectral g k p.1 p.2 (W b)) ≠ 0 :=
    (mul_pos (mul_pos hs (by change 0 < 1 + V b; linarith only [hs]))
      (add_pos hposV hposW)).ne'
  apply ContDiffAt.analyticAt
  exact hn.div ((hV.mul (contDiffAt_const.add hV)).mul (htV.add htW)) hden

/-- On the stationary graph the joint factor equals half the scalar curvature,
which is strictly positive. -/
theorem edgeQuadraticFactor_at_zero {g k : ℝ} {p : ℝ × ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2) :
    edgeQuadraticFactor g k (p, 0) =
      deriv (deriv (scalarSpectral g k p.1 p.2)) (stationaryPoint g k p) / 2 ∧
      0 < edgeQuadraticFactor g k (p, 0) := by
  let w := stationaryPoint g k p
  let t := scalarSpectral g k p.1 p.2
  obtain ⟨hw, hstat⟩ := stationaryPoint_spec hg hk hx hy
  have hc := (scalarSpectral_stationary_curvature hg hk hx hy hw hstat).2
  have dt : deriv t w = 0 := by
    rw [(scalarSpectral_hasDerivAt hg hk hx hy hw).deriv, hstat, zero_div]
  obtain ⟨A, hA0, hA⟩ := exists_analytic_quadratic_factor
    (scalarSpectral_analyticAt hg hk hx hy hw) dt hc
  have hshift : Tendsto (fun s : ℝ ↦ w+s) (𝓝 0) (𝓝 w) := by
    have h : ContinuousAt (fun s : ℝ ↦ w+s) 0 := by fun_prop
    simpa only [add_zero] using h.tendsto
  let B (s : ℝ) := edgeQuadraticFactor g k (p, s)
  have hB : ContinuousAt B 0 :=
    (edgeQuadraticFactor_analyticAt hg hk hx hy (s := 0) (by simpa using hw)).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)
  have heq : B =ᶠ[𝓝[≠] 0] (fun s ↦ A (w+s)) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hshift.eventually hA),
      mem_nhdsWithin_of_mem_nhds (hshift.eventually (lt_mem_nhds hw))] with s hs ha hv
    have h₁ : t (w+s) - t w = s^2 * B s := edgeQuadraticFactor_identity hg hk hx hy hv
    have h₂ : t (w+s) - t w = (w+s-w)^2 * A (w+s) := ha.2.2
    rw [add_sub_cancel_left] at h₂
    exact mul_left_cancel₀ (pow_ne_zero 2 (show s ≠ 0 from hs)) (h₁.symm.trans h₂)
  have hcenter : B 0 = A w := tendsto_nhds_unique
    (hB.tendsto.mono_left nhdsWithin_le_nhds)
    (((hA.self_of_nhds.1.continuousAt.tendsto.comp hshift).mono_left
      nhdsWithin_le_nhds).congr' heq.symm)
  refine ⟨hcenter.trans hA0, ?_⟩
  change 0 < B 0
  rw [hcenter, hA0]
  exact half_pos hc

/-- A single jointly analytic, positive factor gives the quadratic identity on
a neighborhood of (λ,0) for each positive penalty pair λ. -/
theorem edgeQuadraticFactor_near_zero {g k : ℝ} {p : ℝ × ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2) :
    ∀ᶠ a in 𝓝 (p, (0 : ℝ)), AnalyticAt ℝ (edgeQuadraticFactor g k) a ∧
      0 < edgeQuadraticFactor g k a ∧
      scalarSpectral g k a.1.1 a.1.2 (stationaryPoint g k a.1 + a.2) -
        (candidateEdgeValues g k a.1).1 = a.2^2 * edgeQuadraticFactor g k a := by
  have hw := (stationaryPoint_spec hg hk hx hy).1
  have hA : AnalyticAt ℝ (edgeQuadraticFactor g k) (p, (0 : ℝ)) :=
    edgeQuadraticFactor_analyticAt hg hk hx hy (by simpa only [add_zero] using hw)
  have hpos : ∀ᶠ a in 𝓝 (p, (0 : ℝ)), 0 < edgeQuadraticFactor g k a :=
    hA.continuousAt.eventually (lt_mem_nhds (edgeQuadraticFactor_at_zero hg hk hx hy).2)
  have hdomain : Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) ∈ 𝓝 p :=
    (isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hx,hy⟩
  have hW : ContinuousAt (fun a : (ℝ × ℝ) × ℝ ↦ stationaryPoint g k a.1) (p, (0 : ℝ)) :=
    ContinuousAt.comp (x := (p, (0 : ℝ))) (f := Prod.fst) (g := stationaryPoint g k)
      (stationaryPoint_analyticOnNhd hg hk p ⟨hx,hy⟩).continuousAt continuousAt_fst
  have hV : ContinuousAt (fun a : (ℝ × ℝ) × ℝ ↦ stationaryPoint g k a.1 + a.2) (p, (0 : ℝ)) :=
    hW.add (show ContinuousAt (Prod.snd : (ℝ × ℝ) × ℝ → ℝ) (p, (0 : ℝ)) from continuousAt_snd)
  have hs₀ : 0 < stationaryPoint g k p + 0 := by simpa only [add_zero] using hw
  have hpen : ∀ᶠ a in 𝓝 (p, (0 : ℝ)), a.1 ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) :=
    (show ContinuousAt (Prod.fst : (ℝ × ℝ) × ℝ → ℝ × ℝ) (p, (0 : ℝ))
      from continuousAt_fst).eventually hdomain
  have hscalar : ∀ᶠ a in 𝓝 (p, (0 : ℝ)), 0 < stationaryPoint g k a.1 + a.2 :=
    hV.eventually (lt_mem_nhds hs₀)
  filter_upwards [hA.eventually_analyticAt, hpos, hpen, hscalar] with a ha hb hp hs
  exact ⟨ha, hb, edgeQuadraticFactor_identity (p := a.1) (s := a.2) hg hk hp.1 hp.2 hs⟩

/-- The quadratic factor admits an analytic divided difference in s at zero.
Rationalizing the two marginal radicals suffices. For the spectral value in
the denominator, the quadratic identity already supplies a divided difference. -/
theorem edgeQuadraticFactor_hasAnalyticSecant {g k : ℝ} {p : ℝ × ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2) :
    HasAnalyticSecant (edgeQuadraticFactor g k) p := by
  let W := stationaryPoint g k
  let V (a : (ℝ × ℝ) × ℝ) := W a.1 + a.2
  let b := (p,(0 : ℝ))
  have hW : ContDiffAt ℝ ω W p := (stationaryPoint_analyticOnNhd hg hk p ⟨hx,hy⟩).contDiffAt
  have hw : 0 < W p := (stationaryPoint_spec hg hk hx hy).1
  have hv : 0 < V b := by simpa [V,b] using hw
  have hs := HasAnalyticSecant.coord p
  have hV : HasAnalyticSecant V p := (HasAnalyticSecant.param hW).add hs
  have const (c : ℝ) : HasAnalyticSecant (fun _ ↦ c) p :=
    HasAnalyticSecant.param contDiffAt_const
  have marg {γ : ℝ} {l : ℝ × ℝ → ℝ} (hγ : 0 < γ) (hl : 0 < l p)
      (ha : ContDiffAt ℝ ω l p) :
      HasAnalyticSecant (fun a ↦ num γ (l a.1) (W a.1)) p ∧
      HasAnalyticSecant (fun a ↦ slope γ (l a.1) (W a.1)) p ∧
      HasAnalyticSecant (fun a ↦ rem γ (l a.1) (W a.1) a.2) p := by
    let d (q : ℝ × ℝ) := rad γ (l q) (W q)
    have hD := (scalar_root_spec hγ hl hw.le).1
    have hd : 0 < d p := Real.sqrt_pos.mpr hD
    have ad : ContDiffAt ℝ ω d p := by
      dsimp only [d,rad]
      fun_prop (disch := exact hD.ne')
    have hd₀ := HasAnalyticSecant.param ad
    have hL := HasAnalyticSecant.param ha
    have av : HasAnalyticSecant (fun a ↦ rad γ (l a.1) (V a)) p :=
      ((((const (1+γ)).add hL).sq.sub (const (4*γ))).add
        (((const 4).mul hL).mul hV)).sqrt (scalar_root_spec hγ hl hv.le).1
    refine ⟨HasAnalyticSecant.param (u := fun q ↦ num γ (l q) (W q)) ?_,
      HasAnalyticSecant.param (u := fun q ↦ slope γ (l q) (W q)) ?_, ?_⟩
    · change ContDiffAt ℝ ω (fun q ↦ W q + ((1+γ+l q)-d q)/2) p
      fun_prop
    · change ContDiffAt ℝ ω (fun q ↦ 1-l q/d q) p
      fun_prop (disch := exact hd.ne')
    · have hav : 0 < rad γ (l p) (V b) := Real.sqrt_pos.mpr (scalar_root_spec hγ hl hv.le).1
      exact (((const 4).mul hL).div (av.add hd₀) (add_pos hav hd).ne').sq.div
        ((const 4).mul hd₀) (mul_pos (by norm_num) hd).ne'
  obtain ⟨nx,lx,rx⟩ := marg (l := Prod.fst) hg hx contDiffAt_fst
  obtain ⟨ny,ly,ry⟩ := marg (l := Prod.snd) hk hy contDiffAt_snd
  have hq := (scalarSpectralSq_joint_analyticAt hg hk hx hy hw).fun_comp_of_eq
    (show AnalyticAt ℝ (fun q : ℝ × ℝ ↦ (q,W q)) p from (contDiffAt_id.prodMk hW).analyticAt) rfl
  have hn : HasAnalyticSecant (fun a ↦ numeratorRemainder g k a.1.1 a.1.2 (W a.1) a.2) p :=
    (((nx.mul ry).add (ny.mul rx)).add ((lx.add (hs.mul rx)).mul (ly.add (hs.mul ry)))).sub
      (HasAnalyticSecant.param hq.contDiffAt)
  let t (a : (ℝ × ℝ) × ℝ) := scalarSpectral g k a.1.1 a.1.2 (V a)
  have ht : HasAnalyticSecant t p := by
    have at' := (scalarSpectral_joint_analyticAt hg hk hx hy hv).fun_comp_of_eq
      (show AnalyticAt ℝ (fun a : (ℝ × ℝ) × ℝ ↦ (a.1,V a)) b from
        (contDiffAt_fst.prodMk hV.1).analyticAt) rfl
    have hB := edgeQuadraticFactor_analyticAt hg hk hx hy hv
    refine ⟨at'.contDiffAt,fun a ↦ a.2*edgeQuadraticFactor g k a,contDiffAt_snd.mul hB.contDiffAt,?_⟩
    filter_upwards [edgeQuadraticFactor_near_zero hg hk hx hy] with a ha
    simpa only [t,V,add_zero,candidateEdgeValues,pow_two,mul_assoc,W] using ha.2.2
  have ae : ContDiffAt ℝ ω (candidateEdgeValues g k) p := (candidateEdgeValues_analyticOnNhd hg hk p ⟨hx,hy⟩).contDiffAt
  have he := HasAnalyticSecant.param (contDiffAt_fst.comp p ae)
  have hden := (hV.mul ((const 1).add hV)).mul (ht.add he)
  have hpos := (scalar_dyson_solution hg hk hx hy hw).1
  have hvt := (scalar_dyson_solution hg hk hx hy hv).1
  exact hn.div hden (mul_pos (mul_pos hv (by linarith only [hv] : 0 < 1+V b))
    (add_pos hvt hpos)).ne'

end Papers.arxiv_2612_50207.SphericalDesign
