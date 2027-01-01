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

public import Papers.quantum_learning_and_measurement.PulseBoundary

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact synthesis and entropy cost of factored rational laws

Each component is the squared modulus of a scalar rational function with
all zeros in the closed upper half-plane. The common denominator has only
strict upper-half-plane zeros. Lower degree numerators, zero components,
and real zeros are allowed. The resulting law is realized by one common
finite train of projections.
-/

noncomputable section
namespace QuantumLearning.Pulse
open Polynomial Filter Topology MeasureTheory Real
open Complex (normSq)
open scoped InnerProductSpace ComplexConjugate

variable {ι : Type*} [Fintype ι]

/-- `readout` is given by `normSq (v j)`. -/
def readout (v : EuclideanSpace ℂ ι) (j : ι) : ℝ := normSq (v j)

theorem readout_sum (v : EuclideanSpace ℂ ι) : ∑ j, readout v j = ‖v‖ ^ 2 := by
  simp only [readout, Complex.normSq_eq_norm_sq, EuclideanSpace.norm_sq_eq]

theorem readout_law {v : EuclideanSpace ℂ ι} (h : ‖v‖ ^ 2 = 1) : IsLaw (readout v) :=
  ⟨fun _ => Complex.normSq_nonneg _, (readout_sum v).trans h⟩

/-- Exact ideal synthesis with a common readout, the divergent values of
the logarithm confined to a null set, and a finite entropy integral. -/
def Synthesized (p : ι → ℝ) (q : ℝ → ι → ℝ) : Prop :=
  ∃ (b : EuclideanSpace ℂ ι) (u : Train (EuclideanSpace ℂ ι)),
    ‖b‖ ^ 2 = 1 ∧ readout b = p ∧
    (∀ x : ℝ, readout (run u x b) = q x) ∧
    (∀ᵐ x : ℝ, ∀ j, 0 < p j → 0 < q x j) ∧
    Integrable (fun x => relativeEntropy p (q x)) ∧
    (∫ x : ℝ, relativeEntropy p (q x)) = 2 * π * energy u b

/-- Each numerator is a leading constant times a monic polynomial. -/
def numerator (c : ι → ℂ) (r : ι → List ℂ) (z : ℂ) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun j => c j * (rootProduct (r j)).eval z

/-- `reference` is given by `WithLp.toLp 2 fun j => leading (centers l) (r j) (c j)`. -/
def reference (l : List Pole) (c : ι → ℂ) (r : ι → List ℂ) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun j => leading (centers l) (r j) (c j)

/-- `rationalLaw` is given by `normSq (quotient (centers l) (r j) (c j) x)`. -/
def rationalLaw (l : List Pole) (c : ι → ℂ) (r : ι → List ℂ) (x : ℝ) (j : ι) : ℝ :=
  normSq (quotient (centers l) (r j) (c j) x)

lemma numerator_poly {n : ℕ} (c : ι → ℂ) (r : ι → List ℂ)
    (hlen : ∀ j, (r j).length ≤ n) : PolyVec n (numerator c r) := by
  intro y
  refine ⟨∑ j, C (c j * conj (y j)) * rootProduct (r j),
    natDegree_sum_le_of_forall_le _ _ (fun j _ =>
      (natDegree_C_mul_le _ _).trans ((rootProduct_degree _).trans (hlen j))), ?_⟩
  intro z
  rw [PiLp.inner_apply, eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [RCLike.inner_apply, eval_mul, eval_C]
  change c j * _ * _ = _
  ring

lemma numerator_norm {l : List Pole} {c : ι → ℂ} {r : ι → List ℂ}
    (hq : ∀ x, IsLaw (rationalLaw l c r x)) (x : ℝ) :
    ‖numerator c r x‖ ^ 2 = ‖(denominator l).eval (x : ℂ)‖ ^ 2 := by
  have h := (hq x).2
  simp only [rationalLaw, quotient, centers_product, Complex.normSq_div, ← Finset.sum_div] at h
  have hn := (Complex.normSq_pos.mpr (denominator_ne l x)).ne'
  rw [div_eq_iff hn, one_mul] at h
  rw [← readout_sum, ← Complex.normSq_eq_norm_sq]
  exact h

lemma rational_factor (l : List Pole) (c : ι → ℂ) (r : ι → List ℂ)
    (hlen : ∀ j, (r j).length ≤ l.length) (hq : ∀ x, IsLaw (rationalLaw l c r x)) :
    ∃ (b : EuclideanSpace ℂ ι) (u : Train (EuclideanSpace ℂ ι)),
      u.map Prod.fst = l ∧ ‖b‖ ^ 2 = 1 ∧
      ∀ z : ℂ, (rootProduct (centers l)).eval z ≠ 0 → ∀ j,
        run u z b j = quotient (centers l) (r j) (c j) z := by
  obtain ⟨b, u, hl, hb, he⟩ := factor_column l _ (numerator_poly c r hlen) (numerator_norm hq)
  refine ⟨b, u, hl, hb, fun z hz j => ?_⟩
  rw [centers_product] at hz
  rw [← he z hz, PiLp.smul_apply, smul_eq_mul, quotient, centers_product, div_eq_mul_inv,
    mul_comm _ (_⁻¹)]
  rfl

lemma rational_boundary {l : List Pole} {c : ι → ℂ} {r : ι → List ℂ}
    {b : EuclideanSpace ℂ ι} {u : Train (EuclideanSpace ℂ ι)}
    (hlen : ∀ j, (r j).length ≤ l.length)
    (he : ∀ z : ℂ, (rootProduct (centers l)).eval z ≠ 0 → ∀ j,
      run u z b j = quotient (centers l) (r j) (c j) z) (j : ι) :
    b j = leading (centers l) (r j) (c j) ∧
      tangent u b j * conj (b j) = ((centers l).sum - (r j).sum) * normSq (b j) := by
  have h : HasDerivAt (fun t => reciprocalRun u t b j) (tangent u b j) 0 :=
    (EuclideanSpace.proj (𝕜 := ℂ) j).hasFDerivAt.comp_hasDerivAt 0 (reciprocalRun_deriv u b)
  have hlen' : (r j).length ≤ (centers l).length := by rw [centers_length]; exact hlen j
  have hq := quotient_boundary (c := c j) hlen' h
    (fun t ht hn => by rw [reciprocalRun_inv u ht, he _ hn])
  rwa [reciprocalRun_zero] at hq

lemma energy_coordinates (u : Train (EuclideanSpace ℂ ι)) (b : EuclideanSpace ℂ ι) :
    ∑ j, (tangent u b j * conj (b j)).im = energy u b := by
  have h := reciprocal_cost u b
  rw [PiLp.inner_apply] at h
  simp only [RCLike.inner_apply] at h
  rw [← Complex.im_sum, h, Complex.I_mul_im, Complex.ofReal_re]

/-- Factorization and cost equality for a normalized rational response
with outside zeros, with no positivity assumption at isolated real roots. -/
theorem rational_synthesis (l : List Pole) (c : ι → ℂ) (r : ι → List ℂ)
    (hlen : ∀ j, (r j).length ≤ l.length) (hr : ∀ j, Upper (r j))
    (hq : ∀ x, IsLaw (rationalLaw l c r x)) :
    Synthesized (readout (reference l c r)) (rationalLaw l c r) := by
  obtain ⟨b, u, _, hb, he⟩ := rational_factor l c r hlen hq
  have h := rational_boundary hlen he
  have heq : reference l c r = b := PiLp.ext fun j => (h j).1.symm
  rw [heq]
  have hs : ∀ᵐ x : ℝ, ∀ j, 0 < readout b j → 0 < rationalLaw l c r x j := by
    apply ae_all_iff.mpr
    intro j
    simp only [readout, (h j).1]
    exact quotient_positive_ae _ _ _
  refine ⟨b, u, hb, rfl, ?_, hs, ?_⟩
  · intro x
    funext j
    rw [readout, he x (by rw [centers_product]; exact denominator_ne l x)]
    rfl
  · obtain ⟨hi, hval⟩ := entropy_integral (readout_law hb) hq hs
      (fun j => (tangent u b j * conj (b j)).im)
      (fun j => quotient_entropy (centers_upper l) (hr j) (h j).1 (h j).2)
    rw [energy_coordinates] at hval
    exact ⟨hi, hval⟩

end QuantumLearning.Pulse


end

end Papers.quantum_learning_and_measurement
