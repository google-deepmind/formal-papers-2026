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

public import Papers.quantum_learning_and_measurement.FisherResidue

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A block certificate for a complex amplitude derivative

The two elementary completions are combined in the off-diagonal of
one positive block. Its common diagonal is a deterministic process
scaled by the sum of the two radii. This simultaneously controls the
real and imaginary parts after tensoring with another positive block.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Metrology

variable {n k : Type*} {A B E J P : Mat n} {b β r : ℝ}

/-- `hermPart` is given by `(1/2 : ℝ) • (J + Jᴴ)`. -/
def hermPart (J : Mat n) : Mat n := (1/2 : ℝ) • (J + Jᴴ)

lemma hermPart_hermitian (J : Mat n) : (hermPart J).IsHermitian := by
  simp [Matrix.IsHermitian, hermPart, add_comm]

lemma hermParts_sum (J : Mat n) :
    hermPart J + Complex.I • hermPart (-Complex.I • J) = J := by
  unfold hermPart
  rw [conjTranspose_smul, Complex.star_def, map_neg, Complex.conj_I, neg_neg,
    smul_comm Complex.I, smul_add Complex.I, smul_smul, smul_smul, mul_neg,
    Complex.I_mul_I, neg_neg, one_smul, neg_one_smul]
  module

variable [Fintype n]

omit [Fintype n] in
lemma rotate_block [Finite n] {c : ℂ} (hc : c * conj c = 1)
    (h : (fromBlocks A J Jᴴ B).PosSemidef) :
    (fromBlocks A (c • J) (c • J)ᴴ B).PosSemidef := by
  let _ := Fintype.ofFinite n
  classical
  have hh := h.mul_mul_conjTranspose_same
    (fromBlocks (c • (1 : Mat n)) (0 : Mat n) (0 : Mat n) (1 : Mat n))
  simpa only [fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_smul,
    Complex.star_def, conjTranspose_one, conjTranspose_zero, mul_zero, zero_mul, add_zero,
    zero_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul, mul_comm (conj c) c,
        hc,
    one_smul] using hh

omit [Fintype n] in
lemma block_of_sides [Finite n] (hp : (A + E).PosSemidef) (hm : (A - E).PosSemidef) :
    (fromBlocks A E Eᴴ A).PosSemidef := by
  let _ := Fintype.ofFinite n
  have hh := ((repeated_block_psd hp).add
    (rotate_block (c := -1) (by simp) (repeated_block_psd hm))).smul
      (show (0 : ℝ) ≤ 1/2 by norm_num)
  rw [neg_one_smul, fromBlocks_add, fromBlocks_smul, ← conjTranspose_add,
    ← star_trivial (1/2 : ℝ), ← conjTranspose_smul, star_trivial,
    show (1/2 : ℝ) • (A + E + (A - E)) = A by module,
    show (1/2 : ℝ) • (A + E + -(A - E)) = E by module] at hh
  exact hh

omit [Fintype n] in
lemma block_flip [Finite n] (h : (fromBlocks A E Eᴴ B).PosSemidef) :
    (fromBlocks B Eᴴ Eᴴᴴ A).PosSemidef := by
  let _ := Fintype.ofFinite n
  classical
  have hh := h.mul_mul_conjTranspose_same
    (fromBlocks (0 : Mat n) (1 : Mat n) (1 : Mat n) (0 : Mat n))
  simpa [fromBlocks_multiply, fromBlocks_conjTranspose] using hh

variable [DecidableEq n] {V : Submodule ℝ (Mat n)}

/-- A visible part of the amplitude overlap with a common deterministic
majorant. The complementary term is a complex span of process differences. -/
def visible (V : Submodule ℝ (Mat n)) (J : Mat n) (b : ℝ) : Prop :=
  ∃ P E, proc V P ∧ J - E ∈ variations V ∧
    (fromBlocks (b • P) E Eᴴ (b • P)).PosSemidef

theorem visible_of_parts (hv : traceless V) (hb : 0 ≤ β) (hr : 0 ≤ r)
    (h₁ : ∀ F, tester V F → |rp F (hermPart J)| ≤ r)
    (h₂ : ∀ F, tester V F → |rp F (hermPart (-Complex.I • J))| ≤ β) :
    visible V J (β + r) := by
  obtain ⟨P,E,hP,_,he,hep,hem⟩ := residue hv (hermPart_hermitian _) hr h₁
  obtain ⟨Q,F,hQ,_,hf,hfp,hfm⟩ := residue hv (hermPart_hermitian _) hb h₂
  have hle : r • P + β • Q - (β + r) • (1 : Mat n) ∈ V := by
    rw [show r • P + β • Q - (β + r) • (1 : Mat n) =
      r • (P - 1) + β • (Q - 1) by module]
    exact V.add_mem (V.smul_mem _ hP.2) (V.smul_mem _ hQ.2)
  obtain ⟨S,hS,hc⟩ := scaled_of_difference hv (add_nonneg hb hr)
    ((hP.1.smul hr).add (hQ.1.smul hb)) hle
  refine ⟨S,E + Complex.I • F,hS,?_,?_⟩
  · rw [← hermParts_sum J, add_sub_add_comm, ← smul_sub]
    exact (variations V).add_mem (differences_complex he)
      ((variations V).smul_mem _ (differences_complex hf))
  · have h := (block_of_sides hep hem).add
      (rotate_block (c := Complex.I) (by simp) (block_of_sides hfp hfm))
    rw [fromBlocks_add, ← conjTranspose_add, hc] at h
    exact h

omit [DecidableEq n] in
lemma rp_hermPart (J : Mat n) (h : A.IsHermitian) :
    rp A (hermPart J) = rp A J := by
  rw [hermPart, rp_smul, rp_add, rp_conj h]
  ring

variable [Fintype k] {U W : Matrix n k ℂ} {D : Mat n}

omit [DecidableEq n] in
lemma phase_imag (h : A.IsHermitian) (U W : Matrix n k ℂ) :
    rp A (hermPart (-Complex.I • (W * Uᴴ))) = -(Wᴴ * A * U).trace.im := by
  rw [rp_hermPart _ h, rp, Matrix.mul_smul, trace_smul, smul_eq_mul,
    trace_mul_cycle Wᴴ A U, ← Matrix.mul_assoc A W Uᴴ]
  have he : (U * Wᴴ * A).trace = conj (A * W * Uᴴ).trace := by
    rw [← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul,
      conjTranspose_mul, conjTranspose_conjTranspose, h.eq, Matrix.mul_assoc]
  rw [he]
  simp

/-- The imaginary radius and the half-mass derivative give exactly the
scale required in the recursion. Neither need be strictly positive. -/
theorem gauge_visible [Nonempty n] (hv : traceless V)
    (hD : D = W * Uᴴ + U * Wᴴ)
    (hb : ∀ F, tester V F → |(Wᴴ * F * U).trace.im| ≤ β)
    (hr : ∀ F, tester V F → |rp F D| ≤ 2 * r) :
    0 ≤ β + r ∧ visible V (W * Uᴴ) (β + r) := by
  have hb' := le_trans (abs_nonneg _) (hb _ (uniform_tester hv))
  have hr' : 0 ≤ r := by
    linarith only [le_trans (abs_nonneg _) (hr _ (uniform_tester hv))]
  refine ⟨add_nonneg hb' hr',visible_of_parts hv hb' hr' ?_ ?_⟩
  · intro F hf
    rw [hermPart, conjTranspose_mul, conjTranspose_conjTranspose,
      ← hD, rp_smul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
    linarith only [hr F hf]
  · intro F hf
    rw [phase_imag hf.1.isHermitian, abs_neg]
    exact hb F hf


end Phase.Metrology
end

end Papers.quantum_learning_and_measurement
