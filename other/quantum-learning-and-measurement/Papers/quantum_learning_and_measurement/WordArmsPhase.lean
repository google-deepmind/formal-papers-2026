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

public import Papers.quantum_learning_and_measurement.WordArmsTesters

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# From a horizontal derivative to a measured phase

A single signed pair fixes the horizontal direction and the dual defect.
For any alignment parameter the theorem returns a positive cross block,
its real nominal trace, and its actual differentiated imaginary trace.
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.WordArms
open WordContour

variable {n k : Type} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
  {S : Submodule ℝ (Mat n)} {H D A B : Mat n} {V W : Matrix n k ℂ}
  {w r l d s K : ℝ}

/-- The only part of the dual norm needed for the phase bound. -/
def DualBound (V : Matrix n k ℂ) (H D : Mat n) (d : ℝ) : Prop :=
  ∀ h : Mat k, h.IsHermitian →
    2*rp (privateState V D) h - rp (privateState V H) (h*h) ≤ d^2

omit [DecidableEq n] in
theorem dual_rotate (hd : DualBound V H D d) (U : unitaryGroup k ℂ) :
    DualBound (V*U.val) H D d := by
  intro h hh
  have hu : U.valᴴ*U.val = 1 := Unitary.coe_star_mul_self U
  have he (h : Mat k) (M : Mat n) :
      rp (privateState (V*U.val) M) h = rp (privateState V M) (U.val*h*U.valᴴ) := by
    simp only [rp, privateState, conjTranspose_mul, Matrix.mul_assoc]
    rw [trace_mul_comm U.valᴴ]
    simp only [Matrix.mul_assoc]
  have hh' : (U.val*h*U.valᴴ).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, hh.eq, Matrix.mul_assoc]
  have h' := hd _ hh'
  rw [Matrix.mul_assoc (U.val*h) U.valᴴ, ← Matrix.mul_assoc U.valᴴ,
    ← Matrix.mul_assoc U.valᴴ, hu, Matrix.one_mul] at h'
  rw [he,he]
  simpa only [Matrix.mul_assoc] using h'

/-- The measured loss and bound with the physical derivative X'. -/
def Recovered (S : Submodule ℝ (Mat n)) (X X' : Mat n) (r s K d l : ℝ) : Prop :=
  ∃ (Z : Mat n) (y : ℝ), cross S Z ∧ (X*Z).trace = ((1-y : ℝ) : ℂ) ∧
    0 ≤ y ∧ y ≤ loss l * d^2 ∧
    K ≤ r^2*s^2 + r/l * |(X'*Z).trace.im| + 2*r*s*(ratio l)^2*d - d^2

private theorem aligned_basis
    (hx : proc S (V * Vᴴ)) (h : Signed S H D w) (hh : (Wᴴ * H * V).IsHermitian)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hd : 0 ≤ d) (hw : ampSq H W ≤ s ^ 2)
    (hk : K = r ^ 2 * ampSq H W + 2 * r * tag V W D - d ^ 2)
    (ht : DualBound V H D d) (hl : 0 < l) (hl' : l < 1)
    (ha : Aᴴ * A = arm H D l) (hb : Bᴴ * B = arm H D (-l))
    (he : B * V = A * V * scale (fun i => gain l (mean V H D i)))
    (hz : cross S (measured A B l w)) :
    Recovered S (V*Vᴴ) (W*Vᴴ+V*Wᴴ) r s K d l := by
  let Z := measured A B l w
  let o := (V*Vᴴ*Z).trace.re
  let L := ((W*Vᴴ+V*Wᴴ)*Z).trace.im
  have hn := overlap_pos hl hl' h.weight
  have hn' : overlap l w ≤ 1 :=
    Real.sqrt_le_one.mpr (sub_le_self _ (by positivity))
  have hnom : (V*Vᴴ*Z).trace =
      ((2 / overlap l w * ((∑ i, mass V H i * overlap l (mean V H D i))/2) : ℝ) : ℂ) := by
    rw [show Z = (2/overlap l w) • (Aᴴ*B) from rfl, Matrix.mul_smul, trace_smul,
      nominal_trace h.plus h.minus hl hl' ha he, Complex.real_smul, ← Complex.ofReal_mul]
  have ho : o ≤ 1 := (Complex.re_le_norm _).trans (hz.disk hx)
  have ho' : overlap l w * o = ∑ i, mass V H i * overlap l (mean V H D i) := by
    unfold o
    rw [hnom, Complex.ofReal_re]
    field_simp
  have hL : overlap l w * L = 2 * (∑ i, l / overlap l (mean V H D i) * phase V W D i) := by
    unfold L
    rw [show Z = (2/overlap l w) • (Aᴴ*B) from rfl, Matrix.mul_smul, trace_smul,
      Complex.smul_im, smul_eq_mul, derivative_trace h.plus h.minus hl hl' ha hb hh he]
    field_simp
  have hm : ∑ i, mass V H i = 1 := by
    rw [sum_mass, ampSq, rp_comm, h.total.rp_eq hx]
  have hnorm : ∑ i, Real.sqrt (mass W H i)^2 ≤ amp H W ^ 2 := by
    simp only [Real.sq_sqrt (mass_nonneg h.total.1 W _), sum_mass, amp_sq h.total.1, le_refl]
  have hw' : amp H W ≤ s := by
    apply le_of_sq_le_sq _ hs
    rwa [amp_sq h.total.1]
  have hk' : K = r^2*(amp H W)^2 + 2*r*(∑ i, phase V W D i) - d^2 := by
    rw [amp_sq h.total.1, sum_phase, hk]
  obtain ⟨h0,h1,h2⟩ := aligned hl hl' hr (Real.sqrt_nonneg _) hw' hd hn hn'
    (mass_nonneg h.total.1 V) hm (fun i => (mean_properties h.plus h.minus V i).1)
    (diagonal_test h.plus h.minus ht) (fun i => Real.sqrt_nonneg (mass W H i)) hnorm
    (phase_bound h.total.1 h.plus h.minus h.hermitian hh) hk' ho ho' hL
  refine ⟨Z,1-o,hz,?_,h0,h1,h2⟩
  rw [sub_sub_cancel]
  unfold o
  rw [hnom, Complex.ofReal_re]

omit [DecidableEq n] [Fintype n] in
private theorem rotate_pair (V W : Matrix n k ℂ) (U : unitaryGroup k ℂ) :
    (V*U.val)*(W*U.val)ᴴ = V*Wᴴ := by
  have hu : U.val*U.valᴴ = 1 := Unitary.coe_mul_star_self U
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U.val, hu, Matrix.one_mul]

omit [DecidableEq n] in
private theorem rotate_tag (V W : Matrix n k ℂ) (D : Mat n) (U : unitaryGroup k ℂ) :
    tag (V*U.val) (W*U.val) D = tag V W D := by
  rw [tag, tag, trace_mul_cycle, trace_mul_cycle Wᴴ, rotate_pair]

omit [DecidableEq k] in
/-- The joint square completion implies the measured phase bound for
every alignment parameter, with the same defect and cost. -/
theorem recover (hx : proc S (V * Vᴴ)) (h : Signed S H D w)
    (hh : (Wᴴ * H * V).IsHermitian)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hd : 0 ≤ d) (hw : ampSq H W ≤ s ^ 2)
    (hk : K = r ^ 2 * ampSq H W + 2 * r * tag V W D - d ^ 2)
    (ht : DualBound V H D d) (hl : 0 < l) (hl' : l < 1) :
    Recovered S (V*Vᴴ) (W*Vᴴ+V*Wᴴ) r s K d l := by
  classical
  obtain ⟨A,B,U,ha,hb,he,hz⟩ := h.realize hl hl' V
  have hx' : proc S ((V*U.val)*(V*U.val)ᴴ) := by rwa [rotate_pair]
  have hh' : ((W*U.val)ᴴ*H*(V*U.val)).IsHermitian := by
    simpa only [conjTranspose_mul, Matrix.mul_assoc] using
      isHermitian_conjTranspose_mul_mul U.val hh
  have hw' : ampSq H (W*U.val) = ampSq H W := by rw [ampSq, rotate_pair, ampSq]
  have hk' : K = r^2 * ampSq H (W*U.val) + 2*r*tag (V*U.val) (W*U.val) D - d^2 := by
    rw [hw', rotate_tag, hk]
  have hc := aligned_basis hx' h hh' hr hs hd (hw'.le.trans hw) hk'
    (dual_rotate ht U) hl hl' ha hb he hz
  rwa [rotate_pair, rotate_pair, rotate_pair] at hc

end QuantumLearning.WordArms

end

end Papers.quantum_learning_and_measurement
