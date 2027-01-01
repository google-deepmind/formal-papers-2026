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

public import Papers.quantum_learning_and_measurement.BlockMinimax

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An operational separation test

Only binary measurements on the normalized Choi output are needed. The
formulation below multiplies both sides by the Choi dimension, so that
all formulas use the paper's unnormalized variable X.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

namespace Lower

variable {d D κ Ω : Type*} [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  [Fintype κ] [DecidableEq κ] [Fintype Ω] {β ε : ℝ}

/-- `BinaryClose` is given by `∀ E F : Mat D, 0 ≤ E → 0 ≤ F → E + F = 1 → |pair E (X - Y)| + |pair
F (X - Y)| ≤ Fintype.card D * ε`. -/
def BinaryClose (X Y : Mat D) (ε : ℝ) : Prop :=
  ∀ E F : Mat D, 0 ≤ E → 0 ≤ F → E + F = 1 →
    |pair E (X - Y)| + |pair F (X - Y)| ≤ Fintype.card D * ε

private theorem half_pos {K : Mat D} (hk : IsSelfAdjoint K) (hn : ‖K‖ ≤ 1) :
    0 ≤ (1 / 2 : ℝ) • (1 + K) := by
  have ha : algebraMap ℝ (Mat D) ‖K‖ ≤ 1 := by
    simpa only [map_one] using algebraMap_mono (Mat D) hn
  exact smul_nonneg (by norm_num) (neg_le_iff_add_nonneg'.mp
    ((neg_le_neg ha).trans (IsSelfAdjoint.neg_algebraMap_norm_le_self _ hk)))

omit [DecidableEq D] in
theorem pair_sub_left (E F X : Mat D) : pair (E - F) X = pair E X - pair F X := by
  rw [pair, sub_mul, trace_sub, Complex.sub_re, pair, pair]

omit [DecidableEq D] in
theorem pair_sub (E X Y : Mat D) : pair E (X - Y) = pair E X - pair E Y := by
  rw [pair, mul_sub, trace_sub, Complex.sub_re, pair, pair]

theorem BinaryClose.contraction {X Y : Mat D} (h : BinaryClose X Y ε)
    {K : Mat D} (hk : IsSelfAdjoint K) (hn : ‖K‖ ≤ 1) :
    |pair K (X - Y)| ≤ Fintype.card D * ε := by
  let E := (1 / 2 : ℝ) • ((1 : Mat D) + K)
  let F := (1 / 2 : ℝ) • ((1 : Mat D) + -K)
  have he : E + F = 1 := by
    unfold E F
    rw [← smul_add, add_add_add_comm, add_neg_cancel, add_zero, ← two_smul ℝ,
      smul_smul, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]
  have hd : E - F = K := by
    unfold E F
    rw [← smul_sub, add_sub_add_left_eq_sub, sub_neg_eq_add, ← two_smul ℝ, smul_smul,
      one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]
  rw [← hd, pair_sub_left]
  exact (abs_sub _ _).trans (h E F (half_pos hk hn)
    (half_pos hk.neg (by rwa [norm_neg])) he)

theorem BinaryClose.triangle {X Y Z : Mat D} (h₁ : BinaryClose X Z ε)
    (h₂ : BinaryClose Y Z ε) {K : Mat D} (hk : IsSelfAdjoint K) (hn : ‖K‖ ≤ 1) :
    pair K (X - Y) ≤ 2 * Fintype.card D * ε := by
  have h₃ := (abs_le.mp (h₁.contraction hk hn)).2
  have h₄ := (abs_le.mp (h₂.contraction hk hn)).1
  rw [pair_sub] at h₃ h₄ ⊢
  linarith only [h₃, h₄]

/-- If a transcript's estimate is successful for two signed parameters,
they are close in squared Hilbert–Schmidt norm. -/
theorem separation (s : Split D d) (hs : s.DoublesTrace) (hb : 0 < β)
    {H T : Mat d} (hh : IsSelfAdjoint H) (ht : IsSelfAdjoint T)
    (hH : ‖H‖ ≤ β) (hT : ‖T‖ ≤ β) {Y : Mat D}
    (h₁ : BinaryClose (s.base H) Y ε) (h₂ : BinaryClose (s.base T) Y ε) :
    Lower.hs (H - T) ≤ 2 * β * Fintype.card D * ε := by
  let K := (2 * β)⁻¹ • s.signed (H - T)
  have hk : IsSelfAdjoint K := by
    apply IsSelfAdjoint.smul (star_trivial _)
    unfold IsSelfAdjoint
    rw [s.adjoint, (hh.sub ht).star_eq]
  have hn : ‖K‖ ≤ 1 := by
    unfold K
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      inv_mul_le_iff₀ (by positivity), mul_one]
    apply (s.signed_norm _).trans
    linarith only [norm_sub_le H T, hH, hT]
  have h := h₁.triangle h₂ hk hn
  have he : pair K (s.base H - s.base T) = (2 * β)⁻¹ * (2 * Lower.hs (H - T)) := by
    unfold K
    rw [Split.base, Split.base, add_sub_add_left_eq_sub, ← map_sub, pair, smul_mul_assoc,
      trace_smul, hs, Complex.smul_re, smul_eq_mul, hs_self (hh.sub ht), pair]
    simp only [two_mul, Complex.add_re]
  rw [he, inv_mul_le_iff₀ (by positivity)] at h
  linarith only [h]

end Lower


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
