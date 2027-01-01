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

public import Papers.quantum_learning_and_measurement.PhaseCubicBridge
public import Papers.quantum_learning_and_measurement.FisherValues

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Fisher information for the two quadrature effects

The two derivatives need not sum to zero. Their difference is the
derivative of the signed readout and its square is bounded by the full
information of the two outcomes. Amplitude admissibility takes care of
null outcomes, including at a rank-deficient process.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase

open Metrology

/-- Weighted Cauchy–Schwarz for two outcomes, with the null terms included. -/
lemma two_outcome_information {p q a b : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : p + q = 1) (ha : p = 0 → a = 0) (hb : q = 0 → b = 0) :
    (a-b)^2 ≤ a^2/p + b^2/q := by
  rcases hp.eq_or_lt with he|hp'
  · have ha' := ha he.symm
    have hq' : q = 1 := by linarith
    simp [ha',hq']
  rcases hq.eq_or_lt with he|hq'
  · have hb' := hb he.symm
    have hp'' : p = 1 := by linarith
    simp [hb',hp'']
  have he : a^2/p + b^2/q - (a-b)^2 = (q*a + p*b)^2 / (p*q) := by
    field_simp
    linear_combination -(a^2*q + b^2*p) * hs
  exact sub_nonneg.mp (he.symm ▸ div_nonneg (sq_nonneg _) (mul_nonneg hp hq))

variable {n k : Type*} {m : ℕ} {X D Z : Mat n} {H K : Mat (Fin m → n)}

/-- The two outcomes of a joint acceptance test. -/
def bitEffects (H K : Mat (Fin m → n)) : Bool → Mat (Fin m → n) :=
  fun b => if b then H else K

lemma bitEffects_sum (H K : Mat (Fin m → n)) : ∑ b, bitEffects H K b = H + K := by
  simp [bitEffects]

variable [Fintype k] {U W : Matrix n k ℂ}

lemma tangent_gram (m : ℕ) (hX : X = U * Uᴴ) (hD : D = W * Uᴴ + U * Wᴴ) :
    tangent m X D = velocity m U W * (amplitude m U)ᴴ +
      amplitude m U * (velocity m U W)ᴴ := by
  rw [show amplitude m U * (velocity m U W)ᴴ =
    (velocity m U W * (amplitude m U)ᴴ)ᴴ by rw [conjTranspose_mul,conjTranspose_conjTranspose],
    velocity_overlap, tangent_adj, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, hX, hD, tangent_add]

variable [Fintype n]

lemma null_tangent (hX : X = U * Uᴴ) (hD : D = W * Uᴴ + U * Wᴴ)
    (hh : H.PosSemidef) (hp : rp H (copies m X) = 0) : rp H (tangent m X D) = 0 := by
  have hu : copies m X = amplitude m U * (amplitude m U)ᴴ := by rw [amplitude_gram,hX]
  exact null_outcome hu (tangent_gram m hX hD) hh hp

omit [Fintype k] in
lemma trace_power_tangent (m : ℕ) (X D Z : Mat n) :
    (tangent m X D * copies m Z).trace =
      (m:ℂ)*(X*Z).trace^(m-1)*(D*Z).trace := by
  rw [trace_mul_comm, tangent_slots, Matrix.mul_sum, trace_sum, copies]
  simp only [trace_slot_mul, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, Finset.sum_const, nsmul_eq_mul]
  rw [trace_mul_comm Z D, trace_mul_comm Z X]
  ring

omit [Fintype k] in
lemma quadrature_difference {T : Mat n} (ht : T.IsHermitian) (F Z G : Mat n) (u : ℂ) :
    rp (quadrature F Z G u) T - rp (quadrature F Z G (-u)) T = (u * (T*Z).trace).re := by
  rw [rp_comm, rp_comm _ T, quadrature, quadrature, neg_smul, conjTranspose_neg, ← neg_add,
    rp_smul, rp_smul, rp_add, rp_add T (F+G)]
  simp only [rp, Matrix.mul_neg, trace_neg, Complex.neg_re, mul_add, trace_add, Complex.add_re,
      trace_adj ht, Complex.conj_re,
    Matrix.mul_smul, trace_smul, smul_eq_mul]
  ring

variable [DecidableEq n] {V : Submodule ℝ (Mat n)}

omit [Fintype k] in
lemma joint.bit_test (hj : joint V H K) :
    (∀ b, (bitEffects H K b).PosSemidef) ∧ normalized V (∑ b, bitEffects H K b) := by
  rw [bitEffects_sum]
  refine ⟨?_,hj.2.2⟩
  intro b
  cases b
  · exact hj.2.1
  · exact hj.1

theorem joint.signed_le_fisher (hj : joint V H K) (hx : proc V X) (hX : X = U * Uᴴ)
    (hD : D = W * Uᴴ + U * Wᴴ) :
    (rp H (tangent m X D) - rp K (tangent m X D))^2 ≤ fisher (bitEffects H K) X D := by
  have hs : rp H (copies m X) + rp K (copies m X) = 1 := by
    rw [rp, rp, ← Complex.add_re, ← trace_add, ← add_mul, hj.2.2.copies hx, Complex.one_re]
  rw [fisher, Fintype.sum_bool]
  exact two_outcome_information (rp_nonneg hj.1 (copies_psd m hx.1))
    (rp_nonneg hj.2.1 (copies_psd m hx.1)) hs
    (null_tangent hX hD hj.1) (null_tangent hX hD hj.2.1)

theorem joint.fisher_le (hj : joint V H K) [Nonempty n] (hv : traceless V)
    (hx : proc V X) (hX : X = U * Uᴴ) (had : ∃ W, D = W * Uᴴ + U * Wᴴ) :
    fisher (bitEffects H K) X D ≤ jAll V m X D :=
  fisher_le_jAll hv hx hX had hj.bit_test.1 hj.bit_test.2


end Phase
end

end Papers.quantum_learning_and_measurement
