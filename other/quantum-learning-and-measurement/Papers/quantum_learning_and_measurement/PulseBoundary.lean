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

public import Papers.quantum_learning_and_measurement.PulseEntropy

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Rational scalar amplitudes at the reference point

The reciprocal-frequency polynomial has constant term one. A drop of
degree in the numerator gives a zero reference amplitude, so its logarithm
never enters the entropy calculation.
-/

noncomputable section
namespace QuantumLearning.Pulse
open Polynomial Filter Topology MeasureTheory Real
open Complex (normSq)
open scoped ComplexConjugate

/-- `reversedProduct` in rational scalar amplitudes at the reference point. -/
def reversedProduct : List ℂ → ℂ → ℂ
  | [], _ => 1
  | z :: r, t => (1 - z * t) * reversedProduct r t

lemma reversedProduct_zero (r : List ℂ) : reversedProduct r 0 = 1 := by
  induction r with
  | nil => rfl
  | cons z r ih => simp [reversedProduct, ih]

lemma reversedProduct_deriv (r : List ℂ) :
    HasDerivAt (reversedProduct r) (-r.sum) 0 := by
  induction r with
  | nil => simpa [List.sum_nil] using! (hasDerivAt_const (0 : ℂ) (1 : ℂ))
  | cons z r ih =>
    refine ((((hasDerivAt_id' (0 : ℂ)).const_mul z).const_sub 1).mul ih).congr_deriv ?_
    simp [reversedProduct_zero, add_comm]

lemma reversedProduct_inv (r : List ℂ) {t : ℂ} (ht : t ≠ 0) :
    reversedProduct r t = t ^ r.length * (rootProduct r).eval t⁻¹ := by
  induction r with
  | nil => simp [reversedProduct, rootProduct]
  | cons z r ih =>
    rw [reversedProduct, ih, rootProduct_eval, List.length_cons, pow_succ]
    field_simp

/-- The reference value of a scalar quotient in factored form. -/
def leading (l r : List ℂ) (c : ℂ) : ℂ := if r.length = l.length then c else 0

/-- `quotient` is given by `(c * (rootProduct r).eval z) / (rootProduct l).eval z`. -/
def quotient (l r : List ℂ) (c z : ℂ) : ℂ :=
  (c * (rootProduct r).eval z) / (rootProduct l).eval z

lemma extend_zero {f g : ℂ → ℂ} (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
    (h : ∀ᶠ t in 𝓝 (0 : ℂ), t ≠ 0 → f t = g t) : f =ᶠ[𝓝 0] g := by
  have hp : f =ᶠ[𝓝[≠] 0] g := eventually_nhdsWithin_iff.mpr h
  have he : f 0 = g 0 := tendsto_nhds_unique_of_eventuallyEq
    hf.continuousWithinAt.tendsto hg.continuousWithinAt.tendsto hp
  filter_upwards [h] with t ht
  by_cases h0 : t = 0
  · rwa [h0]
  · exact ht h0

/-- Quotient derivative in reciprocal frequency, with its reference weight. -/
theorem quotient_boundary {l r : List ℂ} {c y : ℂ} {g : ℂ → ℂ}
    (hlen : r.length ≤ l.length) (hg : HasDerivAt g y 0)
    (he : ∀ t : ℂ, t ≠ 0 → (rootProduct l).eval t⁻¹ ≠ 0 →
      g t = quotient l r c t⁻¹) :
    g 0 = leading l r c ∧
      y * conj (g 0) = (l.sum - r.sum) * normSq (g 0) := by
  have hd := (reversedProduct_deriv l).mul hg
  have hc := ((continuousAt_id.pow (l.length - r.length)).mul
    ((reversedProduct_deriv r).continuousAt)).const_mul c
  have heq : (fun t => reversedProduct l t * g t) =ᶠ[𝓝 (0 : ℂ)]
      (fun t => c * (t ^ (l.length - r.length) * reversedProduct r t)) := by
    refine extend_zero hd.continuousAt hc ?_
    have hn := (reversedProduct_deriv l).continuousAt.eventually_ne
      (by rw [reversedProduct_zero]; exact one_ne_zero)
    filter_upwards [hn] with t ht ht0
    rw [reversedProduct_inv l ht0] at ht
    have hne := (mul_ne_zero_iff.mp ht).2
    rw [he t ht0 hne, quotient, reversedProduct_inv l ht0, reversedProduct_inv r ht0,
      ← mul_assoc (t ^ _), ← pow_add, Nat.sub_add_cancel hlen]
    rw [mul_assoc, mul_div_cancel₀ _ hne]
    ring
  have hh := heq.eq_of_nhds
  rw [reversedProduct_zero, reversedProduct_zero, one_mul, mul_one] at hh
  by_cases hlen' : r.length = l.length
  · rw [hlen', Nat.sub_self, pow_zero, mul_one] at hh
    simp only [hlen', Nat.sub_self, pow_zero, one_mul] at heq
    have hder := hd.unique (((reversedProduct_deriv r).const_mul c).congr_of_eventuallyEq heq)
    rw [reversedProduct_zero, one_mul, hh] at hder
    have hy : y = (l.sum - r.sum) * c := by linear_combination hder
    rw [hh, hy, mul_assoc, Complex.mul_conj]
    simp [leading, hlen']
  · rw [zero_pow (by omega : l.length - r.length ≠ 0), mul_zero] at hh
    simp [hh, leading, hlen']

/-- The component contributes a symmetric integral equal to the imaginary
part of the weighted derivative. A zero reference term contributes zero. -/
theorem quotient_entropy {l r : List ℂ} {c b y : ℂ} (hl : Upper l) (hr : Upper r)
    (hb : b = leading l r c)
    (hy : y * conj b = (l.sum - r.sum) * normSq b) :
    SymIntegral (fun x : ℝ => normSq b * log (normSq b / normSq (quotient l r c x)))
      (y * conj b).im := by
  rw [hy, Complex.im_mul_ofReal, Complex.sub_im, mul_comm _ (normSq b)]
  by_cases h : b = 0
  · simpa [h] using SymIntegral.zero
  have hlen : r.length = l.length := by
    by_contra hn
    exact h (by simpa [leading, hn] using hb)
  rw [leading, ite_eq_left hlen] at hb
  subst c
  refine ((symmetric_log_ratio hl hr hlen.symm).mul (normSq b)).congr ?_
  filter_upwards [rootProduct_ae_ne l, rootProduct_ae_ne r] with x hx hrx
  have h0 := (Complex.normSq_pos.mpr h).ne'
  have h1 := (Complex.normSq_pos.mpr hx).ne'
  have h2 := (Complex.normSq_pos.mpr hrx).ne'
  rw [quotient, Complex.normSq_div, Complex.normSq_mul]
  have hh : normSq b / (normSq b * normSq ((rootProduct r).eval (x : ℂ)) /
      normSq ((rootProduct l).eval (x : ℂ))) =
      normSq ((rootProduct l).eval (x : ℂ)) / normSq ((rootProduct r).eval (x : ℂ)) := by
    field_simp
  rw [hh]

lemma quotient_positive_ae (l r : List ℂ) (c : ℂ) :
    ∀ᵐ x : ℝ, 0 < normSq (leading l r c) → 0 < normSq (quotient l r c x) := by
  filter_upwards [rootProduct_ae_ne l, rootProduct_ae_ne r] with x hx hr h
  have hc : c ≠ 0 := by
    intro he
    simp [leading, he] at h
  exact Complex.normSq_pos.mpr (div_ne_zero (mul_ne_zero hc hr) hx)

end QuantumLearning.Pulse


end

end Papers.quantum_learning_and_measurement
