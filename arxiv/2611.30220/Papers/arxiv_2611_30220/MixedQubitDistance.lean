/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.SharpGuessingEquality
public import Papers.arxiv_2611_30220.FidelityExamples

/-!
# Trace distance from a common pure qubit signal

Testing the signal against the complement of its pure projector separates the two joint
states even when the label priors differ. Adapted from the author's Lean companion to
arXiv:2611.30220v1.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.MixedQubit

open Matrix Representations ClassicalCurve Quadratic Pinching Measurement Fidelity
open scoped BigOperators MatrixOrder ComplexOrder Kronecker

open scoped Classical in
/-- Trace distance on joint density matrices, using half the trace of the matrix absolute value. -/
@[expose] def traceDistance {D : Type*} [Fintype D] (A B : Matrix D D ℂ) : ℝ :=
  (CFC.abs (A - B)).trace.re / 2

/-- The trace of the product of two positive semidefinite matrices has nonnegative real part. -/
theorem trace_pair_nonneg {D : Type*} [Fintype D] {E A : Matrix D D ℂ}
    (hE : E.PosSemidef) (hA : A.PosSemidef) : 0 ≤ (E * A).trace.re := by
  rw [← root_contract A hA, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm _ (signalRoot A).conjTranspose, ← Matrix.mul_assoc]
  exact (RCLike.nonneg_iff.mp (hE.conjTranspose_mul_mul_same _).trace_nonneg).1

/-- An effect tested against a traceless Hermitian matrix is bounded by half its trace norm. -/
theorem test_le_half_trace_abs {D : Type*} [Fintype D] [DecidableEq D]
    {H E : Matrix D D ℂ} (hH : IsSelfAdjoint H) (ht : H.trace = 0)
    (hE : E.PosSemidef) (hC : (1 - E).PosSemidef) :
    (E * H).trace.re ≤ (CFC.abs H).trace.re / 2 := by
  have h₁ := trace_pair_nonneg hC (CFC.posPart_nonneg H).posSemidef
  have h₂ := trace_pair_nonneg hE (CFC.negPart_nonneg H).posSemidef
  have htr := congrArg (fun M : Matrix D D ℂ ↦ M.trace.re) (CFC.posPart_sub_negPart H hH)
  simp only [Matrix.trace_sub, Complex.sub_re, ht, Complex.zero_re] at htr
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re] at h₁
  rw [← CFC.posPart_add_negPart H hH, Matrix.trace_add, Complex.add_re]
  conv_lhs => rw [← CFC.posPart_sub_negPart H hH]
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  linarith

private def weights (p : Fin 2 → ℝ) := diagonal (fun x ↦ (p x : ℂ))

private theorem weights_density {p : Fin 2 → ℝ} (hp : p ∈ probabilitySimplex (Fin 2)) :
    (weights p).PosSemidef ∧ (weights p).trace = 1 := by
  refine ⟨Matrix.PosSemidef.diagonal (fun x ↦ by simpa [Complex.le_def] using hp.1 x), ?_⟩
  rw [weights, Matrix.trace_diagonal, ← Complex.ofReal_sum, hp.2, Complex.ofReal_one]

/-- A classical record with prior `p` and the same qubit signal at each label. -/
@[expose] def record (p : Fin 2 → ℝ) (σ : Matrix (Fin 2) (Fin 2) ℂ) :=
  jointState (signalBlocks p (fun _ ↦ σ))

private theorem record_eq (p : Fin 2 → ℝ) (σ : Matrix (Fin 2) (Fin 2) ℂ) :
    record p σ = weights p ⊗ₖ σ := by
  ext ⟨x, i⟩ ⟨y, j⟩
  by_cases h : x = y
  · subst y
    simp [record, jointState, signalBlocks, weights, Matrix.kroneckerMap_apply, Matrix.smul_apply,
      Complex.real_smul]
  · simp [record, jointState, weights, Matrix.kroneckerMap_apply, h]

theorem mixed_density : mixedQubit.PosSemidef ∧ mixedQubit.trace = 1 := by
  refine ⟨Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 1 / 2), ?_⟩
  norm_num [mixedQubit, Matrix.trace_smul, Complex.real_smul]

private theorem projector_idem {v : Fin 2 → ℂ} (hv : amplitude v v = 1) :
    projector v * projector v = projector v := by
  simp only [projector, vecMulVec_mul_vecMulVec, show star v ⬝ᵥ v = 1 from hv, one_smul]

theorem mixed_ne_projector {v : Fin 2 → ℂ} (hv : amplitude v v = 1) :
    mixedQubit ≠ projector v := by
  intro h
  have hid := projector_idem hv
  rw [← h] at hid
  have entry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).re) hid
  norm_num [mixedQubit, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply] at entry

/-- Every common pure-signal record, including one with different priors, is at least half
a unit of trace distance from the mixed-signal record. -/
theorem mixed_pure_distance_lower {p q : Fin 2 → ℝ}
    (hp : p ∈ probabilitySimplex (Fin 2)) (hq : q ∈ probabilitySimplex (Fin 2))
    {v : Fin 2 → ℂ} (hv : amplitude v v = 1) :
    1 / 2 ≤ traceDistance (record p mixedQubit) (record q (projector v)) := by
  let P := projector v
  let C := 1 - P
  let E := (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ C
  let A := weights p ⊗ₖ mixedQubit
  let B := weights q ⊗ₖ P
  obtain ⟨hP, hPt⟩ := projector_density v hv
  have hCP : C * P = 0 := by rw [show C = 1 - P from rfl, Matrix.sub_mul, Matrix.one_mul,
    show P * P = P from projector_idem hv, sub_self]
  have hC : C.PosSemidef := by
    have hh : C.IsHermitian := Matrix.isHermitian_one.sub hP.isHermitian
    have hsq : C.conjTranspose * C = C := by
      rw [hh.eq, show C * C = C * (1 - P) from rfl, Matrix.mul_sub, Matrix.mul_one, hCP, sub_zero]
    exact hsq ▸ Matrix.posSemidef_conjTranspose_mul_self C
  have hCt : C.trace = 1 := by
    change (1 - projector v).trace = 1
    rw [Matrix.trace_sub, hPt]
    norm_num
  have hEC : (1 - E).PosSemidef := by
    have hsum : (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ P + E = 1 := by
      rw [show E = (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ C from rfl, ← Matrix.kronecker_add,
        show P + C = 1 by dsimp [C]; abel, Matrix.one_kronecker_one]
    rw [sub_eq_of_eq_add hsum.symm]
    exact Matrix.PosSemidef.one.kronecker hP
  have hH : IsSelfAdjoint (A - B) :=
    ((weights_density hp).1.kronecker mixed_density.1).isHermitian.sub
      ((weights_density hq).1.kronecker hP).isHermitian
  have ht : (A - B).trace = 0 := by
    simp only [A, B, P, Matrix.trace_sub, Matrix.trace_kronecker, (weights_density hp).2,
      (weights_density hq).2, mixed_density.2, hPt, one_mul, sub_self]
  have hEA : (E * A).trace = 1 / 2 := by
    simp only [E, A, ← Matrix.mul_kronecker_mul, mixedQubit, Matrix.mul_smul,
      Matrix.mul_one, Matrix.trace_kronecker, (weights_density hp).2, one_mul, Matrix.trace_smul,
      hCt]
    norm_num [Complex.real_smul]
  have hEB : E * B = 0 := by
    simp only [E, B, ← Matrix.mul_kronecker_mul, hCP, Matrix.kronecker_zero]
  have h := test_le_half_trace_abs hH ht (Matrix.PosSemidef.one.kronecker hC) hEC
  rw [Matrix.mul_sub, Matrix.trace_sub, hEA, hEB, Matrix.trace_zero, sub_zero] at h
  rw [traceDistance, record_eq, record_eq]
  convert h using 1
  norm_num

private theorem mixed_sub_projector_sq {v : Fin 2 → ℂ} (hv : amplitude v v = 1) :
    (mixedQubit - projector v) * (mixedQubit - projector v) = mixedQubit * mixedQubit := by
  let P := projector v
  have hhalf : (1 / 2 : ℝ) • P + (1 / 2 : ℝ) • P = P := by rw [← add_smul]; norm_num
  change (mixedQubit - P) * (mixedQubit - P) = _
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, show P * P = P from projector_idem hv]
  have h₁ : mixedQubit * P = (1 / 2 : ℝ) • P := by
    rw [mixedQubit, Matrix.smul_mul, Matrix.one_mul]
  have h₂ : P * mixedQubit = (1 / 2 : ℝ) • P := by
    rw [mixedQubit, Matrix.mul_smul, Matrix.mul_one]
  rw [h₁, h₂]
  abel_nf at hhalf ⊢
  linear_combination (norm := abel) -hhalf

/-- The marginal distance from the maximally mixed qubit to any pure qubit is one half. -/
theorem mixed_projector_distance {v : Fin 2 → ℂ} (hv : amplitude v v = 1) :
    traceDistance mixedQubit (projector v) = 1 / 2 := by
  let H := mixedQubit - projector v
  have hh : IsSelfAdjoint H :=
    mixed_density.1.isHermitian.sub (projector_density v hv).1.isHermitian
  have habs : CFC.abs H = mixedQubit := by
    rw [CFC.abs, CFC.sqrt_eq_iff _ _ (star_mul_self_nonneg _) mixed_density.1.nonneg, hh.star_eq]
    exact (mixed_sub_projector_sq hv).symm
  change (CFC.abs H).trace.re / 2 = 1 / 2
  rw [habs, mixed_density.2, Complex.one_re]

/-- With matching priors every common pure signal realizes distance exactly one half. -/
theorem mixed_pure_distance {p : Fin 2 → ℝ} (hp : p ∈ probabilitySimplex (Fin 2))
    {v : Fin 2 → ℂ} (hv : amplitude v v = 1) :
    traceDistance (record p mixedQubit) (record p (projector v)) = 1 / 2 := by
  let P := projector v
  let H := mixedQubit - P
  have hs : H * H = mixedQubit * mixedQubit := mixed_sub_projector_sq hv
  let W := weights p
  have hdiff : record p mixedQubit - record p P = W ⊗ₖ H := by
    apply sub_eq_of_eq_add
    rw [record_eq, record_eq, ← Matrix.kronecker_add, show H + P = mixedQubit by dsimp [H]; abel]
  have hHerm : IsSelfAdjoint (W ⊗ₖ H) := by
    rw [← hdiff, record_eq, record_eq]
    exact ((weights_density hp).1.kronecker mixed_density.1).isHermitian.sub
      ((weights_density hp).1.kronecker (projector_density v hv).1).isHermitian
  have habs : CFC.abs (W ⊗ₖ H) = W ⊗ₖ mixedQubit := by
    rw [CFC.abs, CFC.sqrt_eq_iff _ _ (star_mul_self_nonneg _)
      ((weights_density hp).1.kronecker mixed_density.1).nonneg, hHerm.star_eq,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hs]
  change (CFC.abs (record p mixedQubit - record p P)).trace.re / 2 = 1 / 2
  rw [hdiff, habs, Matrix.trace_kronecker, show W.trace = 1 from (weights_density hp).2,
    mixed_density.2, one_mul, Complex.one_re]

end Papers.arxiv_2611_30220.MixedQubit
