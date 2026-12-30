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

public import Papers.quantum_learning_and_measurement.PulseSynthesis
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Scalar spectral factorization on the frequency line

For a complex polynomial which is real and nonnegative at all real
arguments, we construct an upper-half-plane root list for its spectral
factor. Conjugation supplies the second root of each nonreal pair. At
a real root, the first quotient has opposite signs to the left and right,
so continuity supplies the second copy. The identically zero polynomial
is included in the constant case.
-/

noncomputable section
namespace QuantumLearning.Pulse
open Polynomial Filter Topology Real
open Complex (normSq)
open scoped ComplexConjugate

/-- `NonnegPoly` is given by `∀ x : ℝ, (p.eval (x : ℂ)).im = 0 ∧ 0 ≤ (p.eval (x : ℂ)).re`. -/
def NonnegPoly (p : ℂ[X]) : Prop :=
  ∀ x : ℝ, (p.eval (x : ℂ)).im = 0 ∧ 0 ≤ (p.eval (x : ℂ)).re

namespace NonnegPoly
variable {p : ℂ[X]}

lemma reflected (h : NonnegPoly p) : p.map (conj : ℂ →+* ℂ) = p := by
  apply eq_of_real_eval
  intro x
  rw [eval_conjugate, Complex.conj_ofReal]
  exact Complex.conj_eq_iff_im.mpr (h x).1

lemma conj_root (h : NonnegPoly p) {z : ℂ} (hz : p.IsRoot z) : p.IsRoot (conj z) := by
  have e := congrArg (eval (conj z)) h.reflected
  rw [eval_conjugate, Complex.conj_conj, hz.eq_zero, map_zero] at e
  exact e.symm

lemma upper_root (h : NonnegPoly p) (hp : 0 < p.natDegree) :
    ∃ z : ℂ, 0 ≤ z.im ∧ p.IsRoot z := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root p (natDegree_pos_iff_degree_pos.mp hp).ne'
  rcases le_total 0 z.im with he | he
  · exact ⟨z, he, hz⟩
  · exact ⟨conj z, by simpa using he, h.conj_root hz⟩

/-- A real zero cannot have odd multiplicity. Here we extract the
second copy directly from the sign change of the linear factor. -/
lemma second_real_root (h : NonnegPoly p) {a : ℝ} {q : ℂ[X]}
    (hq : (X - C (a : ℂ)) * q = p) : q.IsRoot (a : ℂ) := by
  have e (x : ℝ) : (x - a) * (q.eval (x : ℂ)).im = 0 ∧
      0 ≤ (x - a) * (q.eval (x : ℂ)).re := by
    have hh := h x
    rwa [← hq, eval_mul, eval_sub, eval_X, eval_C, ← Complex.ofReal_sub,
      Complex.im_ofReal_mul, Complex.re_ofReal_mul] at hh
  have hr : Continuous (fun x : ℝ => (q.eval (x : ℂ)).re) :=
    Complex.continuous_re.comp (q.continuous.comp Complex.continuous_ofReal)
  have hi : Continuous (fun x : ℝ => (q.eval (x : ℂ)).im) :=
    Complex.continuous_im.comp (q.continuous.comp Complex.continuous_ofReal)
  have hpos : 0 ≤ (q.eval (a : ℂ)).re := by
    refine ge_of_tendsto ((hr.continuousWithinAt (s := Set.Ioi a) (x := a)).tendsto) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact nonneg_of_mul_nonneg_right (e x).2 (sub_pos.mpr hx)
  have hneg : (q.eval (a : ℂ)).re ≤ 0 := by
    refine le_of_tendsto ((hr.continuousWithinAt (s := Set.Iio a) (x := a)).tendsto) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact nonpos_of_mul_nonneg_right (e x).2 (sub_neg.mpr hx)
  apply Complex.ext
  · exact le_antisymm hneg hpos
  · refine tendsto_nhds_unique_of_eventuallyEq
      (hi.continuousWithinAt (s := Set.Ioi a) (x := a)).tendsto tendsto_const_nhds ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (mul_eq_zero.mp (e x).1).resolve_left (sub_pos.mpr hx).ne'

lemma second_root (h : NonnegPoly p) {z : ℂ} (hz : p.IsRoot z) {q : ℂ[X]}
    (hq : (X - C z) * q = p) : q.IsRoot (conj z) := by
  by_cases he : conj z = z
  · obtain ⟨a, rfl⟩ := Complex.conj_eq_iff_real.mp he
    rw [Complex.conj_ofReal]
    exact h.second_real_root hq
  · have hh := (h.conj_root hz).eq_zero
    rw [← hq, eval_mul, eval_sub, eval_X, eval_C] at hh
    exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr he)

lemma quotient_nonneg (h : NonnegPoly p) {z : ℂ} {q : ℂ[X]}
    (hq : (X - C z) * ((X - C (conj z)) * q) = p) : NonnegPoly q := by
  have e (x : ℝ) (hx : x ≠ z.re) : (q.eval (x : ℂ)).im = 0 ∧ 0 ≤ (q.eval (x : ℂ)).re := by
    have hn : 0 < normSq ((x : ℂ) - z) := Complex.normSq_pos.mpr (by
      intro he
      exact hx (by simpa using congrArg Complex.re (sub_eq_zero.mp he)))
    have hh := h x
    have hc : (x : ℂ) - conj z = conj ((x : ℂ) - z) := by simp
    rw [← hq, eval_mul, eval_mul, eval_sub, eval_sub, eval_X, eval_C, eval_C, hc,
      ← mul_assoc, Complex.mul_conj, Complex.im_ofReal_mul, Complex.re_ofReal_mul] at hh
    exact ⟨(mul_eq_zero.mp hh.1).resolve_left hn.ne', nonneg_of_mul_nonneg_right hh.2 hn⟩
  intro x
  by_cases hx : x = z.re
  · subst x
    have hr : Continuous (fun t : ℝ => (q.eval (t : ℂ)).re) :=
      Complex.continuous_re.comp (q.continuous.comp Complex.continuous_ofReal)
    have hi : Continuous (fun t : ℝ => (q.eval (t : ℂ)).im) :=
      Complex.continuous_im.comp (q.continuous.comp Complex.continuous_ofReal)
    constructor
    · refine tendsto_nhds_unique_of_eventuallyEq
        (hi.continuousWithinAt (s := {z.re}ᶜ) (x := z.re)).tendsto tendsto_const_nhds ?_
      filter_upwards [self_mem_nhdsWithin] with t ht using (e t ht).1
    · refine ge_of_tendsto
        (hr.continuousWithinAt (s := {z.re}ᶜ) (x := z.re)).tendsto ?_
      filter_upwards [self_mem_nhdsWithin] with t ht using (e t ht).2
  · exact e x hx

/-- A degree 2n nonnegative polynomial is the squared modulus of a factor
of degree at most n with no root in the lower half-plane, or is zero. -/
theorem spectral_factor (h : NonnegPoly p) {n : ℕ} (hd : p.natDegree ≤ 2 * n) :
    ∃ (c : ℂ) (r : List ℂ), r.length ≤ n ∧ Upper r ∧
      ∀ x : ℝ, p.eval (x : ℂ) = (normSq (c * (rootProduct r).eval (x : ℂ)) : ℂ) := by
  induction n generalizing p with
  | zero =>
    obtain ⟨w, rfl⟩ := natDegree_eq_zero.mp (by omega : p.natDegree = 0)
    have hw := h 0
    rw [eval_C] at hw
    refine ⟨(√w.re : ℂ), [], le_rfl, by simp [Upper], fun x => ?_⟩
    simp only [eval_C, rootProduct, eval_one, mul_one, Complex.normSq_ofReal,
      ← sq, Real.sq_sqrt hw.2]
    exact Complex.ext rfl hw.1
  | succ n ih =>
    by_cases hp : p.natDegree = 0
    · obtain ⟨c, r, hr, hu, he⟩ := ih h (by omega)
      exact ⟨c, r, by omega, hu, he⟩
    obtain ⟨z, hz, hz'⟩ := h.upper_root (Nat.pos_of_ne_zero hp)
    let q := p /ₘ (X - C z)
    have hq : (X - C z) * q = p := mul_divByMonic_eq_iff_isRoot.mpr hz'
    let s := q /ₘ (X - C (conj z))
    have hs : (X - C (conj z)) * s = q :=
      mul_divByMonic_eq_iff_isRoot.mpr (h.second_root hz' hq)
    have hsp : (X - C z) * ((X - C (conj z)) * s) = p := by rw [hs, hq]
    have hd' : s.natDegree ≤ 2 * n := by
      unfold s q
      rw [natDegree_divByMonic _ (monic_X_sub_C _), natDegree_divByMonic _ (monic_X_sub_C _),
        natDegree_X_sub_C, natDegree_X_sub_C]
      omega
    obtain ⟨c, r, hr, hu, he⟩ := ih (h.quotient_nonneg hsp) hd'
    refine ⟨c, z :: r, Nat.succ_le_succ hr, ?_, fun x => ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hm
      · exact hz
      · exact hu w hm
    · have hc : (x : ℂ) - conj z = conj ((x : ℂ) - z) := by simp
      rw [← hsp, eval_mul, eval_mul, eval_sub, eval_sub, eval_X, eval_C, eval_C, hc,
        ← mul_assoc, Complex.mul_conj, he, rootProduct_eval,
        mul_left_comm c, Complex.normSq_mul ((x : ℂ) - z), Complex.ofReal_mul]

end NonnegPoly

section Law
variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem readout_continuous (j : ι) :
    Continuous (fun v : EuclideanSpace ℂ ι => readout v j) := by
  simp only [readout, Complex.normSq_eq_norm_sq]
  exact ((EuclideanSpace.proj (𝕜 := ℂ) j).continuous.norm.pow 2)

theorem Synthesized.reference_limit {p : ι → ℝ} {q : ℝ → ι → ℝ}
    (h : Synthesized p q) (j : ι) :
    Tendsto (fun x => q x j) atTop (𝓝 (p j)) ∧
    Tendsto (fun x => q x j) atBot (𝓝 (p j)) := by
  obtain ⟨b, u, _, rfl, he, _⟩ := h
  simp_rw [← he]
  have hc := (readout_continuous j).tendsto b
  exact ⟨hc.comp (run_limit u b).1, hc.comp (run_limit u b).2⟩

/-- A rational probability law with nonnegative polynomial numerators
admits exact synthesis at the relative entropy cost. The normalization
already implies the required nonnegativity of the polynomials. -/
theorem polynomial_law_synthesis (l : List Pole) (p : ι → ℝ) (q : ℝ → ι → ℝ)
    (hq : ∀ x, IsLaw (q x)) (ht : ∀ j, Tendsto (fun x => q x j) atTop (𝓝 (p j)))
    (hpoly : ∀ j, ∃ w : ℂ[X], w.natDegree ≤ 2 * l.length ∧
      ∀ x : ℝ, w.eval (x : ℂ) = ((q x j * normSq ((denominator l).eval (x : ℂ)) : ℝ) : ℂ)) :
    Synthesized p q := by
  have hs (j : ι) : ∃ (c : ℂ) (r : List ℂ), r.length ≤ l.length ∧ Upper r ∧
      ∀ x : ℝ, q x j = normSq (quotient (centers l) r c x) := by
    obtain ⟨w, hw, he⟩ := hpoly j
    have hn : NonnegPoly w := by
      intro x
      rw [he, Complex.ofReal_im, Complex.ofReal_re]
      exact ⟨rfl, mul_nonneg ((hq x).1 j) (Complex.normSq_nonneg _)⟩
    obtain ⟨c, r, hr, hu, hv⟩ := hn.spectral_factor hw
    refine ⟨c, r, hr, hu, fun x => ?_⟩
    have hd := (Complex.normSq_pos.mpr (denominator_ne l x)).ne'
    rw [quotient, centers_product, Complex.normSq_div, eq_div_iff hd]
    exact Complex.ofReal_injective ((he x).symm.trans (hv x))
  choose c r hlen hu he using hs
  have eq : q = rationalLaw l c r := funext fun x => funext fun j => he j x
  have h := rational_synthesis l c r hlen hu (by rwa [← eq])
  rw [← eq] at h
  have ep : p = readout (reference l c r) :=
    funext fun j => tendsto_nhds_unique (ht j) (h.reference_limit j).1
  rwa [ep]

end Law
end QuantumLearning.Pulse


end

end Papers.quantum_learning_and_measurement
