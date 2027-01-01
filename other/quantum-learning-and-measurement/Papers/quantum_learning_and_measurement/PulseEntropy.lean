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

public import Papers.quantum_learning_and_measurement.PulseLog

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Logarithmic integrals of polynomial factors and finite relative entropy

Real roots are allowed. The logarithm in Lean is total, so the theorem
also verifies that zero likelihood on a positive reference component is
confined to a null set in the rational case.
-/

noncomputable section
namespace QuantumLearning.Pulse
open Real Filter Topology MeasureTheory Polynomial
open Complex (normSq)
open scoped InnerProductSpace ComplexConjugate

/-- Polynomial with the specified roots and leading coefficient one. -/
def rootProduct : List ℂ → ℂ[X]
  | [] => 1
  | z :: r => (X - C z) * rootProduct r

/-- `Upper` is given by `∀ z ∈ r, 0 ≤ z.im`. -/
def Upper (r : List ℂ) : Prop := ∀ z ∈ r, 0 ≤ z.im

/-- `centers` is given by `l.map Subtype.val`. -/
def centers (l : List Pole) : List ℂ := l.map Subtype.val

lemma centers_length (l : List Pole) : (centers l).length = l.length := List.length_map _

lemma centers_upper (l : List Pole) : Upper (centers l) := by
  intro z hz
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hz
  exact a.property.le

lemma centers_product (l : List Pole) : rootProduct (centers l) = denominator l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (X - C a.val) * rootProduct (centers l) = _
    rw [ih, denominator]

lemma rootProduct_eval (z : ℂ) (r : List ℂ) (x : ℂ) :
    (rootProduct (z :: r)).eval x = (x - z) * (rootProduct r).eval x := by
  rw [rootProduct, eval_mul, eval_sub, eval_X, eval_C]

lemma rootProduct_degree (r : List ℂ) : (rootProduct r).natDegree ≤ r.length := by
  induction r with
  | nil => simp [rootProduct]
  | cons z r ih =>
    rw [rootProduct]
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X_sub_C, List.length_cons]
    omega

lemma ae_not_root (z : ℂ) : ∀ᵐ x : ℝ, (x : ℂ) - z ≠ 0 := by
  have he : ∀ᵐ x : ℝ, x ≠ z.re := by
    rw [ae_iff]
    simp
  exact he.mono fun x hx h => hx (by simpa using congrArg Complex.re (sub_eq_zero.mp h))

lemma rootProduct_ae_ne (r : List ℂ) :
    ∀ᵐ x : ℝ, (rootProduct r).eval (x : ℂ) ≠ 0 := by
  induction r with
  | nil => simp [rootProduct]
  | cons z r ih =>
    filter_upwards [ae_not_root z, ih] with x hx hy
    rw [rootProduct_eval]
    exact mul_ne_zero hx hy

lemma log_root (z : ℂ) (x : ℝ) :
    log (normSq ((x : ℂ) - z)) = logQuad z.re z.im x := by
  simp [logQuad, Complex.normSq_apply, sq]

theorem symmetric_log_product {r : List ℂ} (hr : Upper r) :
    SymIntegral (fun x : ℝ => log (normSq ((rootProduct r).eval (x : ℂ))) -
      r.length * logQuad 0 0 x) r.sum.im := by
  induction r with
  | nil => simpa [rootProduct] using SymIntegral.zero
  | cons z r ih =>
    have h1 := symmetric_log_root z.re (hr z (by simp))
    have h2 := ih (fun w hw => hr w (by simp [hw]))
    rw [List.sum_cons, Complex.add_im]
    refine (h1.add h2).congr ?_
    filter_upwards [ae_not_root z, rootProduct_ae_ne r] with x hx hy
    rw [rootProduct_eval, Complex.normSq_mul, Real.log_mul
      (Complex.normSq_pos.mpr hx).ne' (Complex.normSq_pos.mpr hy).ne',
      log_root, List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

/-- Equal degrees cancel the common divergent term. -/
theorem symmetric_log_ratio {r s : List ℂ} (hr : Upper r) (hs : Upper s)
    (hlen : r.length = s.length) :
    SymIntegral (fun x : ℝ => log
      (normSq ((rootProduct r).eval (x : ℂ)) / normSq ((rootProduct s).eval (x : ℂ))))
      (r.sum.im - s.sum.im) := by
  refine ((symmetric_log_product hr).sub (symmetric_log_product hs)).congr ?_
  filter_upwards [rootProduct_ae_ne r, rootProduct_ae_ne s] with x hx hy
  rw [hlen, Real.log_div (Complex.normSq_pos.mpr hx).ne' (Complex.normSq_pos.mpr hy).ne']
  ring

variable {ι : Type*} [Fintype ι]

/-- Finite-outcome D(p ‖ q), with zero reference terms vanishing. -/
def relativeEntropy (p q : ι → ℝ) : ℝ := ∑ j, p j * log (p j / q j)

theorem relativeEntropy_nonneg {p q : ι → ℝ} (hp : IsLaw p) (hq : IsLaw q)
    (hs : ∀ j, 0 < p j → 0 < q j) : 0 ≤ relativeEntropy p q := by
  have h (j) : p j - q j ≤ p j * log (p j / q j) := by
    rcases (hp.1 j).eq_or_lt with hz | hj
    · rw [← hz, zero_mul, zero_sub]
      exact neg_nonpos.mpr (hq.1 j)
    · have hk := hs j hj
      have he := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hk hj)) hj.le
      rw [mul_sub, mul_div_cancel₀ _ hj.ne', mul_one, ← inv_div, Real.log_inv] at he
      linarith
  have he := Finset.sum_le_sum (s := Finset.univ) fun j _ => h j
  rwa [Finset.sum_sub_distrib, hp.2, hq.2, sub_self] at he

/-- Componentwise symmetric limits suffice for a full Lebesgue identity. -/
theorem entropy_integral {p : ι → ℝ} {q : ℝ → ι → ℝ} (hp : IsLaw p)
    (hq : ∀ x, IsLaw (q x)) (hs : ∀ᵐ x, ∀ j, 0 < p j → 0 < q x j)
    (d : ι → ℝ)
    (hd : ∀ j, SymIntegral (fun x => p j * log (p j / q x j)) (d j)) :
    Integrable (fun x => relativeEntropy p (q x)) ∧
      (∫ x : ℝ, relativeEntropy p (q x)) = 2 * π * ∑ j, d j := by
  have hi := SymIntegral.sum Finset.univ _ _ hd
  exact hi.nonneg (hs.mono fun x hx => relativeEntropy_nonneg hp (hq x) hx)

end QuantumLearning.Pulse


end

end Papers.quantum_learning_and_measurement
