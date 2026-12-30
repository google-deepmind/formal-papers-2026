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

public import Papers.quantum_learning_and_measurement.EchoEntry

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Stabilized trace-norm tests of a Choi matrix

The reference has the input dimension.  Inputs to the induced norm may be
non-Hermitian.  In particular, the off-diagonal matrix units are legal.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace Phase.UnitaryMemory
open QuantumLearning.Block.Lower

variable {D : Type} [Fintype D] [DecidableEq D]

/-- Apply the channel with unscaled Choi matrix C and preserve the reference. -/
def echoAmplified (C : Mat (D × D)) (X : Mat (D × D)) : Mat (D × D) :=
  Matrix.of fun i j => ∑ p, ∑ q, C (i.1,p) (j.1,q) * X (p,i.2) (q,j.2)

/-- Half the stabilized induced trace norm of the channel difference. -/
def echoHalfDiamond (C B : Mat (D × D)) : ℝ :=
  sSup {a : ℝ | ∃ X : Mat (D × D), traceNorm X ≤ 1 ∧
    traceNorm (echoAmplified C X - echoAmplified B X) / 2 = a}

theorem echoSingle_traceNorm (i j : D) : traceNorm (Matrix.single i j (1 : ℂ)) = 1 := by
  have he : CFC.abs (Matrix.single i j (1 : ℂ)) = Matrix.single j j (1 : ℂ) := by
    apply CFC.sqrt_unique
    · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single, star_one,
        Matrix.single_mul_single_same, Matrix.single_mul_single_same]
    have hp := Matrix.posSemidef_conjTranspose_mul_self (Matrix.single i j (1 : ℂ))
    rwa [Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same,
      one_mul, ← Matrix.nonneg_iff_posSemidef] at hp
  rw [traceNorm, he, Matrix.trace_single_eq_same, Complex.one_re]

private lemma echo_traceNorm_entries (Y : Mat D) :
    traceNorm Y ≤ ∑ i, ∑ j, ‖Y j i‖ := by
  obtain ⟨K,hk,he⟩ := trace_dual Y
  rw [← he, pair, Matrix.trace]
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have h := witness_trace (Matrix.single j i (1 : ℂ)) hk
  rw [Matrix.trace_mul_comm, Matrix.trace_single_mul, one_smul, echoSingle_traceNorm] at h
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) h

private lemma echo_amplified_entry_bound (C : Mat (D × D)) {X : Mat (D × D)}
    (hx : traceNorm X ≤ 1) (i j : D × D) :
    ‖echoAmplified C X i j‖ ≤ ∑ p, ∑ q, ‖C (i.1,p) (j.1,q)‖ := by
  rw [echoAmplified, Matrix.of_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) ((bound_entry _ _ _).trans hx)

theorem echoHalfDiamond_bound (C B : Mat (D × D)) {X : Mat (D × D)}
    (hx : traceNorm X ≤ 1) :
    traceNorm (echoAmplified C X - echoAmplified B X) / 2 ≤ echoHalfDiamond C B := by
  refine le_csSup ?_ ⟨X,hx,rfl⟩
  let f := fun (A : Mat (D × D)) (i j : D × D) => ∑ p, ∑ q, ‖A (i.1,p) (j.1,q)‖
  refine ⟨(∑ i, ∑ j, (f C j i + f B j i))/2, ?_⟩
  rintro _ ⟨Z,hz,rfl⟩
  refine div_le_div_of_nonneg_right ((echo_traceNorm_entries _).trans ?_) (by norm_num)
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [Matrix.sub_apply]
  exact (norm_sub_le _ _).trans (add_le_add
    (echo_amplified_entry_bound C hz j i) (echo_amplified_entry_bound B hz j i))

/-- `echoSlice` is given by `Matrix.of fun i j => C (i,p) (j,q)`. -/
def echoSlice (C : Mat (D × D)) (p q : D) : Mat D :=
  Matrix.of fun i j => C (i,p) (j,q)

theorem echoAmplified_single (C : Mat (D × D)) (p q r : D) :
    echoAmplified C (Matrix.single (p,r) (q,r) 1) =
      echoSlice C p q ⊗ₖ Matrix.single r r 1 := by
  ext ⟨i,a⟩ ⟨j,b⟩ : 1
  by_cases ha : r = a <;> by_cases hb : r = b <;>
    simp [echoAmplified, Matrix.single_apply, ha, hb, echoSlice, ite_and]

private lemma echo_stabilized_test {K : Mat D} (hk : Kᴴ * K ≤ 1) :
    ‖K ⊗ₖ (1 : Mat D)‖ ≤ 1 := by
  apply norm_contraction
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one, Matrix.one_mul]
  have hh := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hk)).kronecker
    (Matrix.PosSemidef.one (n := D))
  apply sub_nonneg.mp
  convert hh.nonneg using 1
  rw [show ((1 : Mat D) - Kᴴ * K) ⊗ₖ (1 : Mat D) =
      (1 : Mat D) ⊗ₖ (1 : Mat D) - (Kᴴ * K) ⊗ₖ (1 : Mat D) by
        ext i j : 1
        simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, sub_mul]]
  rw [Matrix.one_kronecker_one]

theorem echoHalfDiamond_slice (C B : Mat (D × D)) (p q : D)
    {K : Mat D} (hk : Kᴴ * K ≤ 1) :
    ‖(K * echoSlice C p q).trace - (K * echoSlice B p q).trace‖ / 2 ≤ echoHalfDiamond C B := by
  have ht := echoHalfDiamond_bound C B (echoSingle_traceNorm (p,p) (q,p)).le
  rw [echoAmplified_single, echoAmplified_single] at ht
  refine le_trans ?_ ht
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have hh := witness_trace
    (echoSlice C p q ⊗ₖ Matrix.single p p 1 - echoSlice B p q ⊗ₖ Matrix.single p p 1)
    (echo_stabilized_test hk)
  rwa [Matrix.mul_sub, Matrix.trace_sub, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.trace_kronecker,
    Matrix.trace_kronecker, Matrix.trace_single_eq_same, mul_one, mul_one] at hh

end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
