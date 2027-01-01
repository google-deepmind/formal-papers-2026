/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.PhaseMatrix
public import Papers.quantum_learning_and_measurement.PhaseUpper
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Boundary cost of small overlap on a circle arc
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Certification

open Metric Set Filter Topology

/-- `denom` is given by `1-z+s*(1+z)`. -/
def denom (s : ℝ) (z : ℂ) : ℂ := 1-z+s*(1+z)
/-- `arcRatio` is given by `(1-z) / denom s z`. -/
def arcRatio (s : ℝ) (z : ℂ) : ℂ := (1-z) / denom s z
/-- `arcTest` is given by `(arcRatio s z + 2*(arcRatio s z)^2)/3`. -/
def arcTest (s : ℝ) (z : ℂ) : ℂ := (arcRatio s z + 2*(arcRatio s z)^2)/3

lemma denom_ne {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : ‖z‖ ≤ 1) : denom s z ≠ 0 := by
  intro h
  have h1 := congrArg Complex.re h
  simp only [denom,Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,
    Complex.one_re,Complex.zero_re] at h1
  have h2 := (Complex.re_le_norm z).trans hz
  have h3 : -1 ≤ z.re := by linarith [Complex.abs_re_le_norm z,neg_le_abs z.re]
  have hp := mul_nonneg hs.le (show 0 ≤ 1+z.re by linarith)
  have he : z.re = 1 := by linarith
  rw [he] at h1
  linarith

lemma denom_data (s : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    let u := Complex.normSq (1-z)
    Complex.normSq (denom s z) = u+s^2*(4-u) ∧
    (arcRatio s z).re = Complex.normSq (arcRatio s z) := by
  have hn : z.re*z.re + z.im*z.im = 1 := by
    rw [← Complex.normSq_apply,← Complex.sq_norm,hz,one_pow]
  have hA : Complex.normSq (1-z) = 2-2*z.re := by
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,
       Complex.one_im]
    nlinarith only [hn]
  have hB : Complex.normSq (denom s z) = 2-2*z.re+s^2*(2+2*z.re) := by
    simp only [denom,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,
      Complex.one_im,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.ofReal_re,
          Complex.ofReal_im,zero_mul,sub_zero,
      Complex.mul_im,add_zero]
    linear_combination (1-s)^2 * hn
  constructor
  · rw [hA,hB]
    ring
  rw [arcRatio,Complex.div_re,Complex.normSq_div,← add_div,hA]
  congr 1
  simp only [denom,Complex.sub_re,Complex.sub_im,Complex.one_re,
    Complex.one_im,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,sub_zero,
    Complex.mul_im,add_zero]
  linear_combination (1-s) * hn

lemma arc_boundary_deriv {g : ℂ → ℂ} {g' : ℂ} (hg : DifferentiableOn ℂ g (closedBall 0 1))
    (hd : HasDerivAt g g' 1) (hone : g 1 = 1) (hb : ∀ z, ‖z‖ = 1 → ‖g z‖ ≤ 1) :
    0 ≤ g'.re := by
  have h (z : ℂ) (hz : z ∈ closure (ball (0:ℂ) 1)) : ‖g z‖ ≤ 1 :=
    Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball : Bornology.IsBounded (ball (0:ℂ) 1))
    (DifferentiableOn.diffContOnCl (by rw [closure_ball _ one_ne_zero]; exact hg))
    (C := 1) (by
      rw [frontier_ball _ one_ne_zero]
      exact fun u hu => hb u (mem_sphere_zero_iff_norm.mp hu)) hz
  have hh : HasDerivAt g g' ((1:ℝ):ℂ) := by simpa using hd
  apply ge_of_tendsto (hh.real_of_complex.tendsto_slope_zero.mono_left (nhdsLT_le_nhdsNE 0))
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds (show (-1:ℝ) < 0 by norm_num)).filter_mono nhdsWithin_le_nhds]
    with t ht hl
  change t < 0 at ht
  rw [smul_eq_mul,Complex.ofReal_one,hone,Complex.one_re]
  apply mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr ht.le)
  apply sub_nonpos.mpr
  refine (Complex.re_le_norm _).trans (h _ ?_)
  rw [closure_ball _ one_ne_zero,mem_closedBall_zero_iff,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ 1+t)]
  linarith

lemma arcTest_re (s : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    (arcTest s z).re = (arcRatio s z).re*(4*(arcRatio s z).re-1)/3 := by
  have h := (denom_data s hz).2
  rw [Complex.normSq_apply] at h
  rw [arcTest,show (3:ℂ) = ((3:ℝ):ℂ) by norm_num,Complex.div_ofReal_re]
  rw [Complex.add_re,pow_two,Complex.mul_re,show (2:ℂ).re = 2 by norm_num,
    show (2:ℂ).im = 0 by norm_num,
    Complex.mul_re,zero_mul,sub_zero]
  linarith only [h]

lemma arc_le_one (s : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    (arcTest s z).re ≤ 1 := by
  have h := (denom_data s hz).2
  rw [Complex.normSq_apply] at h
  rw [arcTest_re s hz]
  have hh : (arcRatio s z).re ≤ 1 := by nlinarith [sq_nonneg (arcRatio s z).im]
  linarith only [h,hh,sq_nonneg (arcRatio s z).im]

lemma arc_nonpos {s u : ℝ} (hs : 0 < s) (hu : 3 * u ^ 2 ≤ s ^ 2 * (1 - u ^ 2))
    {z : ℂ} (hz : ‖z‖ = 1) (hn : ‖1 - z‖ ≤ 2 * u) :
    (arcTest s z).re ≤ 0 := by
  have he := (denom_data s hz).2
  have hp : 0 < Complex.normSq (denom s z) :=
    Complex.normSq_pos.mpr (denom_ne hs hz.le)
  have hq : (arcRatio s z).re ≤ 1/4 := by
    rw [he,arcRatio,Complex.normSq_div,div_le_iff₀ hp,(denom_data s hz).1]
    have h := pow_le_pow_left₀ (norm_nonneg _) hn 2
    rw [Complex.sq_norm,mul_pow] at h
    linarith only [hu,h,mul_le_mul_of_nonneg_left h (sq_nonneg s)]
  rw [arcTest_re s hz]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (he.ge.trans' (Complex.normSq_nonneg _))
      (by linarith)) (by norm_num)

lemma arcTest_diff {s : ℝ} (hs : 0 < s) :
    DifferentiableOn ℂ (arcTest s) (closedBall 0 1) := by
  intro z hz
  have hne := denom_ne hs (mem_closedBall_zero_iff.mp hz)
  apply DifferentiableAt.differentiableWithinAt
  unfold arcTest arcRatio denom at *
  fun_prop (disch := assumption)

lemma arcTest_one {s : ℝ} (hs : 0 < s) :
    HasDerivAt (arcTest s) (-1/(6*(s:ℂ))) 1 := by
  have hzc : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have h1 := ((hasDerivAt_id' (1:ℂ)).const_sub 1)
  have h2 := h1.add (((hasDerivAt_id' (1:ℂ)).const_add 1).const_mul (s:ℂ))
  have h3 : HasDerivAt (arcRatio s) (-1/(2*(s:ℂ))) 1 := by
    convert h1.div h2 (denom_ne hs (by norm_num : ‖(1:ℂ)‖ ≤ 1)) using 1
    · rfl
    simp only [Pi.add_apply]
    field_simp
    ring
  convert (h3.add ((h3.pow 2).const_mul 2)).div_const 3 using 1
  · rfl
  simp [arcRatio]
  ring

/-- On an arc that starts at chordal distance 2u from 1, suppressing
the modulus by exp(-a) requires a radial derivative of order a/u.
The numerator may be any function holomorphic up to the boundary. -/
theorem arc_cost {s u a : ℝ} (hs : 0 < s) (hu : 3 * u ^ 2 ≤ s ^ 2 * (1 - u ^ 2))
    (ha : 0 ≤ a) {f : ℂ → ℂ} {df : ℂ}
    (hf : DifferentiableOn ℂ f (closedBall 0 1))
    (hd : HasDerivAt f df 1) (hone : f 1 = 1)
    (hb : ∀ z, ‖z‖ = 1 → ‖f z‖ ≤ 1)
    (hsmall : ∀ z, ‖z‖ = 1 → 2 * u ≤ ‖1 - z‖ → ‖f z‖ ≤ Real.exp (-a)) :
    a/(6*s) ≤ df.re := by
  let g (z : ℂ) := f z * Complex.exp ((a:ℂ)*arcTest s z)
  have he : arcTest s 1 = 0 := by simp [arcTest,arcRatio]
  have h1 : g 1 = 1 := by simp [g,he,hone]
  have hg : DifferentiableOn ℂ g (closedBall 0 1) :=
    hf.mul ((arcTest_diff hs).const_mul (a:ℂ)).cexp
  have hD : HasDerivAt g (df-↑(a/(6*s))) 1 := by
    convert hd.mul ((arcTest_one hs).const_mul (a:ℂ)).cexp using 1
    simp [he,hone]
    ring
  have hB (z : ℂ) (hz : ‖z‖ = 1) : ‖g z‖ ≤ 1 := by
    unfold g
    rw [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero]
    rcases le_total ‖1-z‖ (2*u) with h|h
    · refine (mul_le_mul_of_nonneg_right (hb z hz) (Real.exp_pos _).le).trans ?_
      rw [one_mul]
      exact Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonneg_of_nonpos ha (arc_nonpos hs hu hz h))
    refine (mul_le_mul_of_nonneg_right (hsmall z hz h) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_one_iff]
    linarith only [mul_le_mul_of_nonneg_left (arc_le_one s hz) ha]
  have hh := arc_boundary_deriv hg hD h1 hB
  rwa [Complex.sub_re,Complex.ofReal_re,sub_nonneg] at hh

theorem arc_query_cost {ι : Type} [Fintype ι] {u a : ℝ} (hu : 0 < u) (hc : u ≤ 1 / 2)
    (ha : 0 ≤ a) {f : ι → ℂ → ℂ} {df : ι → ℂ}
    (hf : ∀ i, DifferentiableOn ℂ (f i) (closedBall 0 1))
    (hd : ∀ i, HasDerivAt (f i) (df i) 1) (hone : ∀ i, f i 1 = 1)
    (hb : ∀ i z, ‖z‖ = 1 → ‖f i z‖ ≤ 1)
    (hsmall : ∀ i z, ‖z‖ = 1 → 2 * u ≤ ‖1 - z‖ → ‖f i z‖ ≤ Real.exp (-a))
    {n : ℕ} (hsum : (∑ i, df i) = (n : ℂ)) :
    (Fintype.card ι:ℝ)*a/(12*u) ≤ n := by
  have hu' : 3*u^2 ≤ (2*u)^2*(1-u^2) := by
    have he : 0 ≤ (1-4*u^2)*u^2 :=
      mul_nonneg (by nlinarith only [hu,hc]) (sq_nonneg _)
    linarith only [he]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    arc_cost (by positivity : 0 < 2*u) hu' ha (hf i) (hd i) (hone i) (hb i) (hsmall i)
  rw [← Complex.re_sum,hsum,Complex.natCast_re,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul] at hs
  exact le_trans (le_of_eq (by ring)) hs

end Phase.Certification






end

end Papers.quantum_learning_and_measurement
