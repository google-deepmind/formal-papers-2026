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

public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Papers.quantum_learning_and_measurement

noncomputable section

open Complex Real Filter Set Metric Topology Asymptotics
namespace QuantumLearning.Band

/-- A point on the imaginary axis, with real frequency as coordinate. -/
def edge (x : ℝ) : ℂ := x * I

/-- An endpoint of a band shifted into the origin. -/
def atEdge (a : ℝ) (z : ℂ) := z - edge a

/-- The closed right half-plane. -/
def axis (z : ℂ) : Prop := 0 ≤ z.re

@[simp] lemma edge_re (x : ℝ) : (edge x).re = 0 := by simp [edge]
@[simp] lemma edge_im (x : ℝ) : (edge x).im = x := by simp [edge]
@[simp] lemma atEdge_re (a : ℝ) (z : ℂ) : (atEdge a z).re = z.re := by simp [atEdge]
lemma edge_diff (x a : ℝ) : atEdge a (edge x) = edge (x-a) := by
  simp [atEdge, edge, sub_mul]
lemma arg_edge_pos {a : ℝ} (ha : 0 < a) : (edge a).arg = π / 2 := by
  rw [edge, Complex.arg_ofReal_mul ha, Complex.arg_I]
lemma arg_edge_neg {a : ℝ} (ha : a < 0) : (edge a).arg = -(π / 2) := by
  rw [show edge a = ((-a : ℝ) : ℂ) * (-I) by simp [edge],
      Complex.arg_ofReal_mul (neg_pos.mpr ha), Complex.arg_neg_I]

/-- The analytic multiplier for one frequency interval. -/
def boost (a b c : ℝ) (z : ℂ) := Complex.exp
       (((c/π : ℝ) : ℂ) * I * (Complex.log (atEdge b z) - Complex.log (atEdge a z)))

lemma norm_boost (a b c : ℝ) (z : ℂ) :
    ‖boost a b c z‖ = Real.exp (c/π * ((atEdge a z).arg - (atEdge b z).arg)) := by
  simp [boost, Complex.norm_exp, Complex.mul_re, Complex.mul_im, Complex.log_im]
  ring_nf

lemma boost_bounded (a b c : ℝ) (z : ℂ) :
    ‖boost a b c z‖ ≤ Real.exp (|c/π| * (2*π)) := by
  rw [norm_boost,Real.exp_le_exp]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (abs_sub _ _).trans ?_
  linarith [Complex.abs_arg_le_pi (atEdge a z), Complex.abs_arg_le_pi (atEdge b z)]

lemma boost_boundary (a b c x : ℝ) (hab : a < b) (hxa : x ≠ a) (hxb : x ≠ b) :
    ‖boost a b c (edge x)‖ = Real.exp (if x ∈ Ioo a b then c else 0) := by
  rw [norm_boost,edge_diff,edge_diff]
  rcases lt_or_gt_of_ne hxa with h|h
  · rw [arg_edge_neg (sub_neg.mpr h), arg_edge_neg (sub_neg.mpr (h.trans hab)),
        ite_eq_right (fun e => h.not_gt e.1)]
    simp
  · rcases lt_or_gt_of_ne hxb with k|k
    · rw [arg_edge_pos (sub_pos.mpr h),arg_edge_neg (sub_neg.mpr k),
        ite_eq_left (show x ∈ Ioo a b from ⟨h,k⟩)]
      congr 1
      have hπ := Real.pi_pos
      field_simp
      ring
    · rw [arg_edge_pos (sub_pos.mpr h),arg_edge_pos (sub_pos.mpr k),
        ite_eq_right (fun e => k.not_gt e.2)]
      simp

/-- A bounded response holomorphic on the open right half-plane,
continuous up to its boundary. -/
structure Regular (f : ℂ → ℂ) : Prop where
  /-- `Regular.diff` has type `∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ f z`. -/
  diff : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ f z
  /-- `Regular.cont` has type `∀ z : ℂ, 0 ≤ z.re → ContinuousAt f z`. -/
  cont : ∀ z : ℂ, 0 ≤ z.re → ContinuousAt f z
  /-- `Regular.bound` has type `∃ B : ℝ, ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ B`. -/
  bound : ∃ B : ℝ, ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ B

theorem Regular.axis_bound {f : ℂ → ℂ} (h : Regular f)
    (hax : ∀ x : ℝ, ‖f (edge x)‖ ≤ 1) {z : ℂ} (hz : 0 ≤ z.re) : ‖f z‖ ≤ 1 := by
  obtain ⟨B,hB⟩ := h.bound
  have dc : DiffContOnCl ℂ f {z : ℂ | 0 < z.re} := by
    refine ⟨fun z hz => (h.diff z hz).differentiableWithinAt, fun z hz => ?_⟩
    have hc : closure {z : ℂ | 0 < z.re} ⊆ {z : ℂ | 0 ≤ z.re} :=
      closure_minimal (fun z hz => show 0 ≤ z.re from le_of_lt (show 0 < z.re from hz))
        (isClosed_le continuous_const continuous_re)
    exact (h.cont z (hc hz)).continuousWithinAt
  refine PhragmenLindelof.right_half_plane_of_bounded_on_real dc
    ⟨0, by norm_num,0, IsBigO.of_bound B ?_⟩ ?_ hax hz
  · refine eventually_inf_principal.2 (Eventually.of_forall fun u hu => ?_)
    simpa using hB u (le_of_lt (show 0 < u.re from hu))
  · apply isBoundedUnder_of_eventually_le (a := B)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with y hy
    exact hB y hy

theorem Regular.mul {f g : ℂ → ℂ} (hf : Regular f) (hg : Regular g) :
    Regular (fun z => f z * g z) := by
  obtain ⟨B,hB⟩ := hf.bound
  obtain ⟨C,hC⟩ := hg.bound
  refine ⟨fun z h => (hf.diff z h).mul (hg.diff z h),
    fun z h => (hf.cont z h).mul (hg.cont z h),B*C,fun z h => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hB z h) (hC z h) (norm_nonneg _) ((norm_nonneg _).trans (hB z h))

/-- Factor vanishing at the specified band edge. -/
def plug (a ε : ℝ) (z : ℂ) := atEdge a z / (atEdge a z + ε)

lemma den_ne {a ε : ℝ} {z : ℂ} (he : 0 < ε) (hz : 0 ≤ z.re) :
    atEdge a z + ε ≠ 0 := by
  intro h
  have p := congrArg Complex.re h
  simp at p
  linarith

lemma plug_le {a ε : ℝ} {z : ℂ} (he : 0 < ε) (hz : 0 ≤ z.re) :
    ‖plug a ε z‖ ≤ 1 := by
  rw [plug, norm_div, div_le_one (norm_pos_iff.mpr (den_ne he hz))]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
  simp only [atEdge_re, add_re, ofReal_re, add_im, ofReal_im,add_zero]
  nlinarith

lemma plug_regular (a : ℝ) {ε : ℝ} (he : 0 < ε) : Regular (plug a ε) := by
  have aux (z : ℂ) (hz : 0 ≤ z.re) : DifferentiableAt ℂ (plug a ε) z := by
    have d : DifferentiableAt ℂ (atEdge a) z := (differentiableAt_id.sub_const _)
    exact d.div (d.add_const _) (den_ne he hz)
  exact ⟨fun z h => aux z h.le,fun z h => (aux z h).continuousAt,
         1,fun _ h => plug_le he h⟩

/-- Product of the two endpoint factors and the analytic multiplier. -/
def mask (a b c ε : ℝ) (z : ℂ) :=
  (plug a ε z * plug b ε z) * boost a b c z

lemma mask_regular (a b c : ℝ) {ε : ℝ} (he : 0 < ε) :
    Regular (mask a b c ε) := by
  have aux {z : ℂ} (hs : atEdge a z ∈ slitPlane) (ht : atEdge b z ∈ slitPlane) :
      DifferentiableAt ℂ (boost a b c) z := by
    have da : DifferentiableAt ℂ (atEdge a) z := (differentiableAt_id.sub_const _)
    have db : DifferentiableAt ℂ (atEdge b) z := (differentiableAt_id.sub_const _)
    exact (((db.clog ht).sub (da.clog hs)).const_mul _).cexp
  have rp := (plug_regular a he).mul (plug_regular b he)
  constructor
  · intro z hz
    exact (rp.diff z hz).mul (aux (by simp [mem_slitPlane_iff,hz]) (by simp [mem_slitPlane_iff,hz]))
  · intro z hz
    by_cases h : z = edge a ∨ z = edge b
    · have hzero : plug a ε z * plug b ε z = 0 := by
        rcases h with rfl | rfl <;> simp [plug,atEdge]
      have hlim := (rp.cont z hz).tendsto
      simp only [hzero] at hlim
      unfold ContinuousAt mask
      rw [hzero,zero_mul]
      exact hlim.zero_mul_isBoundedUnder_le
        (isBoundedUnder_of_eventually_le (Eventually.of_forall (boost_bounded a b c)))
    have sl (x : ℝ) (hx : z ≠ edge x) : atEdge x z ∈ slitPlane := by
      rw [mem_slitPlane_iff]
      by_cases hp : 0 < z.re
      · exact Or.inl (by simpa using hp)
      · right
        intro hI
        apply hx
        apply Complex.ext
        · simp
          linarith
        · simpa [atEdge, sub_eq_zero] using hI
    exact (rp.cont z hz).mul (aux (sl a (not_or.mp h).1) (sl b (not_or.mp h).2)).continuousAt
  · refine ⟨Real.exp (|c/π| * (2*π)),fun z hz => ?_⟩
    rw [mask, norm_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
        ((mul_le_of_le_one_left (norm_nonneg _) (plug_le he hz)).trans (plug_le he hz))).trans
          (boost_bounded a b c z)

theorem mask_boundary {a b ε : ℝ} (c x : ℝ) (hab : a < b) (he : 0 < ε) :
    ‖mask a b c ε (edge x)‖ ≤ Real.exp (if x ∈ Ioo a b then c else 0) := by
  by_cases h : x = a ∨ x = b
  · rcases h with rfl | rfl <;> simp [mask,plug,atEdge]
  rw [mask, norm_mul, norm_mul,
    boost_boundary a b c x hab (not_or.mp h).1 (not_or.mp h).2]
  have hx : 0 ≤ (edge x).re := by simp
  apply mul_le_of_le_one_left (Real.exp_pos _).le
  exact (mul_le_of_le_one_left (norm_nonneg _) (plug_le he hx)).trans (plug_le he hx)

/-- Affine factor obtained after the reciprocal change of variable. -/
def radialShift (a : ℝ) (z : ℂ) : ℂ := 1 - z * edge a

/-- Endpoint factor in the reciprocal coordinate, including at zero. -/
def zeroPlug (a ε : ℝ) (z : ℂ) :=
  radialShift a z / (radialShift a z + z * ε)

/-- Analytic multiplier written in the reciprocal coordinate near zero. -/
def zeroBoost (a b c : ℝ) (z : ℂ) := Complex.exp
   (((c/π : ℝ) : ℂ) * I * (Complex.log (radialShift b z) - Complex.log (radialShift a z)))

/-- The two endpoint factors and multiplier in the reciprocal coordinate. -/
def zeroMask (a b c ε : ℝ) (z : ℂ) :=
  (zeroPlug a ε z * zeroPlug b ε z) * zeroBoost a b c z

@[simp] lemma radialShift_zero (a : ℝ) : radialShift a 0 = 1 := by simp [radialShift]
@[simp] lemma zeroPlug_zero (a ε : ℝ) : zeroPlug a ε 0 = 1 := by simp [zeroPlug]
@[simp] lemma zeroBoost_zero (a b c : ℝ) : zeroBoost a b c 0 = 1 := by simp [zeroBoost]
@[simp] lemma zeroMask_zero (a b c ε : ℝ) : zeroMask a b c ε 0 = 1 := by simp [zeroMask]

lemma radialShift_deriv (a : ℝ) : HasDerivAt (radialShift a) (-edge a) 0 := by
  unfold radialShift
  convert (((hasDerivAt_id' (0 : ℂ)).mul_const (edge a)).const_sub 1) using 1
  simp

lemma zeroPlug_deriv (a ε : ℝ) : HasDerivAt (zeroPlug a ε) (-(ε : ℂ)) 0 := by
  unfold zeroPlug
  convert (radialShift_deriv a).div
    ((radialShift_deriv a).add ((hasDerivAt_id' (0:ℂ)).mul_const (ε:ℂ))) (by simp) using 1
  simp

lemma zeroBoost_deriv (a b c : ℝ) :
    HasDerivAt (zeroBoost a b c) ((c/π*(b-a):ℝ) : ℂ) 0 := by
  have hh (x : ℝ) := (radialShift_deriv x).clog (by simp [mem_slitPlane_iff])
  have p := (((hh b).sub (hh a)).const_mul (((c/π:ℝ):ℂ) * I)).cexp
  unfold zeroBoost
  convert p using 1
  simp [edge]
  ring_nf
  rw [I_sq]
  ring

lemma zeroMask_deriv (a b c ε : ℝ) :
    HasDerivAt (zeroMask a b c ε) ((c/π*(b-a)-2*ε:ℝ) : ℂ) 0 := by
  have p := ((zeroPlug_deriv a ε).mul (zeroPlug_deriv b ε)).mul (zeroBoost_deriv a b c)
  unfold zeroMask
  convert p using 1
  simp
  ring

lemma mask_radial (a b c ε : ℝ) {t : ℝ} (ht : 0 < t) :
    mask a b c ε (↑(t⁻¹) : ℂ) = zeroMask a b c ε (↑t : ℂ) := by
  have ht' : (↑(t⁻¹) : ℂ) ≠ 0 := by exact_mod_cast (inv_ne_zero ht.ne')
  have hs (x : ℝ) : atEdge x (↑(t⁻¹) : ℂ) = (↑(t⁻¹) : ℂ) * radialShift x t := by
    simp only [atEdge,radialShift, ofReal_inv, mul_sub, mul_one, ← mul_assoc,
      inv_mul_cancel₀ (show (↑t:ℂ) ≠ 0 by exact_mod_cast ht.ne'),one_mul]
  have hl (x : ℝ) : Complex.log (atEdge x ↑(t⁻¹)) =
          Real.log t⁻¹ + Complex.log (radialShift x t) := by
    rw [hs, log_ofReal_mul (inv_pos.mpr ht)]
    intro h
    have := congrArg Complex.re h
    simp [radialShift,edge] at this
  have hp (x : ℝ) : plug x ε (↑(t⁻¹) : ℂ) = zeroPlug x ε t := by
    rw [plug,hs,zeroPlug]
    conv_lhs =>
      arg 2
      arg 2
      rw [show (ε:ℂ) = (↑(t⁻¹) : ℂ) * ((t:ℂ)*ε) by
        rw [ofReal_inv, inv_mul_cancel_left₀ (show (↑t:ℂ) ≠ 0 by exact_mod_cast ht.ne')]]
    rw [← mul_add,mul_div_mul_left _ _ ht']
  simp only [mask,zeroMask,boost,zeroBoost,hp,hl,add_sub_add_left_eq_sub]

end QuantumLearning.Band
end

end Papers.quantum_learning_and_measurement
