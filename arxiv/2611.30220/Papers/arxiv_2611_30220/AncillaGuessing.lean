/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.GuessingAttainment
public import Papers.arxiv_2611_30220.MarginalEigenbases

/-!
# Guessing in the presence of an independent ancillary state

The first assertion of Proposition 25 follows by compressing joint POVMs against
the ancillary density matrix and lifting signal POVMs by the identity.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.Ancilla

open Matrix Measurement DeterminantComparison
open scoped BigOperators ComplexOrder MatrixOrder Kronecker

variable {B C : Type*} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]

/-- The signal effect obtained by compressing a joint effect against the independent state ν. -/
@[expose] def ancillaEffect (ν : Matrix C C ℂ) (E : Matrix (B × C) (B × C) ℂ) : Matrix B B ℂ :=
  let S := (1 : Matrix B B ℂ) ⊗ₖ CFC.sqrt ν
  partialTraceRight (S * E * S)

/-- Compression preserves positive semidefiniteness, including for singular ancillas. -/
theorem ancillaEffect_posSemidef (ν : Matrix C C ℂ) (E : Matrix (B × C) (B × C) ℂ)
    (hE : E.PosSemidef) : (ancillaEffect ν E).PosSemidef := by
  let S := (1 : Matrix B B ℂ) ⊗ₖ CFC.sqrt ν
  have hs : S.conjTranspose = S := by
    dsimp only [S]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    rw [show (CFC.sqrt ν).conjTranspose = CFC.sqrt ν from
      (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq]
  apply partialTraceRight_posSemidef
  simpa only [hs] using hE.conjTranspose_mul_mul_same S

/-- Compression of an identity-summing family is identity-summing on the signal system. -/
theorem sum_ancillaEffect {Y : Type*} [Fintype Y] (ν : Matrix C C ℂ)
    (hν : ν.PosSemidef) (ht : ν.trace = 1)
    (E : Y → Matrix (B × C) (B × C) ℂ) (hsum : ∑ y, E y = 1) :
    ∑ y, ancillaEffect ν (E y) = 1 := by
  let S := (1 : Matrix B B ℂ) ⊗ₖ CFC.sqrt ν
  have h : (∑ y, ancillaEffect ν (E y)) = partialTraceRight (∑ y, S * E y * S) := by
    ext i j
    simp only [ancillaEffect, S, partialTraceRight, Matrix.sum_apply]
    exact Finset.sum_comm
  rw [h, ← Finset.sum_mul, ← Finset.mul_sum, hsum, Matrix.mul_one]
  change partialTraceRight (((1 : Matrix B B ℂ) ⊗ₖ _) * (1 ⊗ₖ _)) = _
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, CFC.sqrt_mul_sqrt_self _
    hν.nonneg]
  ext i j
  change (∑ b, (1 : Matrix B B ℂ) i j * ν b b) = _
  rw [← Finset.mul_sum, show ∑ b, ν b b = 1 from ht, mul_one]

omit [DecidableEq B] in
private theorem trace_partial_pair (H : Matrix (B × C) (B × C) ℂ) (R : Matrix B B ℂ) :
    ((partialTraceRight H) * R).trace = (H * (R ⊗ₖ (1 : Matrix C C ℂ))).trace := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, partialTraceRight, Finset.sum_mul,
    Fintype.sum_prod_type, kroneckerMap_apply]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ j, ∑ c, H (i,c) (j,c) * R j i) =
    ∑ c, ∑ j, ∑ d, H (i,c) (j,d) * (R j i * (1 : Matrix C C ℂ) d c)
  rw [Finset.sum_comm]
  simp [Matrix.one_apply, mul_ite]

/-- Partial trace after weighting a joint effect by the ancilla square root preserves its
trace pairing with every product input. The ancillary density may be singular. -/
theorem ancilla_trace_pairing (ν : Matrix C C ℂ) (hν : ν.PosSemidef) (E : Matrix (B × C) (B × C) ℂ)
    (R : Matrix B B ℂ) :
    (ancillaEffect ν E * R).trace = (E * (R ⊗ₖ ν)).trace := by
  let S := (1 : Matrix B B ℂ) ⊗ₖ CFC.sqrt ν
  let T := R ⊗ₖ (1 : Matrix C C ℂ)
  have hs : S * T * S = R ⊗ₖ ν := by
    simp only [S, T, ← mul_kronecker_mul, one_mul, mul_one,
      CFC.sqrt_mul_sqrt_self _ hν.nonneg]
  change (partialTraceRight (S * E * S) * R).trace = _
  rw [trace_partial_pair]
  change (S * E * S * T).trace = _
  calc
    _ = (S * (E * (S * T))).trace := by simp only [Matrix.mul_assoc]
    _ = ((E * (S * T)) * S).trace := trace_mul_comm _ _
    _ = (E * (R ⊗ₖ ν)).trace := by rw [Matrix.mul_assoc, hs]

/-- Every joint guessing measurement has a signal measurement with the same success,
and every signal measurement has a joint lift. No inverse of the ancilla is used. -/
theorem attainable_success_product {X : Type*} [Fintype X] (A : X → Matrix B B ℂ)
    (ν : Matrix C C ℂ) (hν : ν.PosSemidef) (ht : ν.trace = 1) :
    success (fun x ↦ A x ⊗ₖ ν) '' {M | QuantumCounterexample.IsPOVM M} =
      success A '' {M | QuantumCounterexample.IsPOVM M} := by
  ext r
  constructor
  · rintro ⟨E, hE, rfl⟩
    refine ⟨fun x ↦ ancillaEffect ν (E x),
      ⟨fun x ↦ ancillaEffect_posSemidef ν _ (hE.1 x), sum_ancillaEffect ν hν ht E hE.2⟩, ?_⟩
    exact Finset.sum_congr rfl fun x _ ↦ congrArg Complex.re (ancilla_trace_pairing ν hν _ _)
  · rintro ⟨M, hM, rfl⟩
    refine ⟨fun x ↦ M x ⊗ₖ (1 : Matrix C C ℂ), ⟨fun x ↦ (hM.1 x).kronecker .one, ?_⟩, ?_⟩
    · calc
        _ = (∑ x, M x) ⊗ₖ (1 : Matrix C C ℂ) := by
          ext ⟨i,j⟩ ⟨k,l⟩
          simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]
        _ = _ := by rw [hM.2, Matrix.one_kronecker_one]
    · unfold success
      simp only [← mul_kronecker_mul, one_mul, trace_kronecker, ht, mul_one]

/-- Appending a fixed ancillary density preserves the optimal guessing probability. -/
theorem guessingProbability_product {X : Type*} [Fintype X] (A : X → Matrix B B ℂ)
    (ν : Matrix C C ℂ) (hν : ν.PosSemidef) (ht : ν.trace = 1) :
    guessingProbability (fun x ↦ A x ⊗ₖ ν) = guessingProbability A :=
  congrArg sSup (attainable_success_product A ν hν ht)

end Papers.arxiv_2611_30220.Ancilla
