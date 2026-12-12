/-
Copyright (c) 2026 the Omega Institute and Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.PinchingConvexity

/-!
# Lemma 4 for arbitrary orthogonal pinching projections

Adapted from the author's Lean companion and the Omega Institute's Apache-2.0 sources at
revision `d3e1e931e66ad4a3f54c95ef96cf723edcd7e792`.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.Pinching

open Matrix Set Representations
open scoped BigOperators ComplexOrder MatrixOrder

/-- The pure-state matrix associated with an amplitude vector. -/
@[expose] def projector {D : Type*} (v : D → ℂ) := vecMulVec v (star v)

/-- The Hermitian inner product in coordinates. -/
@[expose] def amplitude {D : Type*} [Fintype D] (v w : D → ℂ) := star v ⬝ᵥ w

/-- A finite orthogonal resolution of the identity. -/
structure Resolution (X D : Type*) [Fintype X] [Fintype D] [DecidableEq D] where
  /-- The projection onto each pinching block. -/
  P : X → Matrix D D ℂ
  /-- Each projection is self-adjoint. -/
  hermitian : ∀ x, (P x).IsHermitian
  /-- Each projection fixes its range. -/
  idempotent : ∀ x, P x * P x = P x
  /-- Distinct blocks are orthogonal. -/
  orthogonal : ∀ x y, x ≠ y → P x * P y = 0
  /-- The blocks span the whole space. -/
  complete : ∑ x, P x = 1

variable {X D : Type*} [Fintype X] [Fintype D] [DecidableEq D] (R : Resolution X D)

/-- Pinching by a resolution of the identity. -/
@[expose] def pinch (A : Matrix D D ℂ) := ∑ x, R.P x * A * R.P x

/-- The increase in subentropy after pinching. -/
@[expose] def pinchingGain (A : Matrix D D ℂ) := matrixSubentropy (pinch R A) - matrixSubentropy A

/-- Stack the projections to embed the state into a space with coordinate blocks. -/
@[expose] def embedding : Matrix (X × D) D ℂ := fun i j ↦ R.P i.1 i.2 j

/-- The state in the coordinate-block representation of the resolution. -/
@[expose] def embed (A : Matrix D D ℂ) := embedding R * A * (embedding R).conjTranspose

theorem embedding_isometry : (embedding R).conjTranspose * embedding R = 1 := by
  ext i j
  calc
    _ = ∑ x, (R.P x * R.P x) i j := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, embedding,
        (R.hermitian _).apply]
    _ = (∑ x, R.P x) i j := by simp only [R.idempotent, Matrix.sum_apply]
    _ = _ := congrFun₂ R.complete i j

theorem embedding_inner (v w : D → ℂ) :
    amplitude (embedding R *ᵥ v) (embedding R *ᵥ w) = amplitude v w := by
  rw [amplitude, Matrix.star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, embedding_isometry,
    one_mulVec, amplitude]

theorem embed_projector (v : D → ℂ) :
    embed R (projector v) = projector (embedding R *ᵥ v) := by
  simp only [embed, projector, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

theorem embed_trace (A : Matrix D D ℂ) : (embed R A).trace = A.trace := by
  rw [embed, Matrix.trace_mul_cycle, embedding_isometry, Matrix.one_mul]

private theorem block_entry (A : Matrix D D ℂ) (x y : X) (i j : D) :
    embed R A (x,i) (y,j) = (R.P x * A * R.P y) i j := by
  simp only [embed, embedding, Matrix.mul_apply, Matrix.conjTranspose_apply, (R.hermitian _).apply]

private theorem left_pinching (x : X) (A : Matrix D D ℂ) :
    R.P x * pinch R A = R.P x * A * R.P x := by
  classical
  rw [pinch, Matrix.mul_sum, Finset.sum_eq_single x]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, R.idempotent]
  · intro y _ hy
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, R.orthogonal x y hy.symm, Matrix.zero_mul,
      Matrix.zero_mul]
  · simp

variable [DecidableEq X]

theorem embed_pinch (A : Matrix D D ℂ) :
    embed R (pinch R A) = blockPinch (embed R A) := by
  ext ⟨x,i⟩ ⟨y,j⟩
  simp only [blockPinch, block_entry, left_pinching, Matrix.mul_assoc]
  by_cases h : x = y
  · subst y
    simp [R.idempotent]
  · simp [h, R.orthogonal x y h]

theorem embed_gain (A : Matrix D D ℂ) :
    matrixSubentropy (blockPinch (embed R A)) - matrixSubentropy (embed R A) =
      pinchingGain R A := by
  unfold pinchingGain
  rw [← embed_pinch]
  simp only [embed, matrixSubentropy_isometric_embedding _ _ (embedding_isometry R)]

/-- Squared norm of the component in the range of the projection indexed by `x`. -/
@[expose] def blockMass (v : D → ℂ) (x : X) : ℝ := ∑ j, Complex.normSq ((R.P x *ᵥ v) j)

omit [DecidableEq X] in
theorem blockMass_eq_norm_sq (v : D → ℂ) (x : X) :
    blockMass R v x = ‖(WithLp.toLp 2 (R.P x *ᵥ v) : EuclideanSpace ℂ D)‖^2 := by
  simp only [blockMass, EuclideanSpace.norm_sq_eq, Complex.sq_norm]

omit [DecidableEq X] in
theorem blockMass_probability (v : D → ℂ) (hv : amplitude v v = 1) :
    blockMass R v ∈ Set.range (simplexCoordinates X) := by
  apply mem_simplexWeights.mpr
  refine ⟨fun x ↦ Finset.sum_nonneg (fun _ _ ↦ Complex.normSq_nonneg _), ?_⟩
  have hcoord (x : X) (j : D) : (embedding R *ᵥ v) (x,j) = (R.P x *ᵥ v) j := rfl
  have h := (embedding_inner R v v).trans hv
  have he : (↑(∑ x, blockMass R v x) : ℂ) = 1 := by
    simpa only [amplitude, dotProduct, Pi.star_apply, Fintype.sum_prod_type, hcoord, blockMass,
      Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self, starRingEnd_apply] using h
  exact_mod_cast he

omit [DecidableEq X] in
theorem embed_density (A : Matrix D D ℂ) (hA : A.PosSemidef) (ht : A.trace = 1) :
    (embed R A).PosSemidef ∧ (embed R A).trace = 1 :=
  ⟨hA.mul_mul_conjTranspose_same _, (embed_trace R A).trans ht⟩

include R in
omit [DecidableEq X] in
theorem nonempty_blocks_of_trace (A : Matrix D D ℂ) (ht : A.trace = 1) : Nonempty (X × D) := by
  by_contra! h
  have : IsEmpty (X × D) := h
  have he := (embed_trace R A).trans ht
  simp [Matrix.trace] at he

/-- For every finite orthogonal resolution, the gain is nonnegative and
convex on density matrices and at a pure state equals Q of the block masses. -/
theorem lemma_four :
    ConvexOn ℝ {A : Matrix D D ℂ | A.PosSemidef ∧ A.trace = 1} (pinchingGain R) ∧
    (∀ A : Matrix D D ℂ, A.PosSemidef → A.trace = 1 → 0 ≤ pinchingGain R A) ∧
    ∀ v : D → ℂ, amplitude v v = 1 →
      pinchingGain R (projector v) = classicalSubentropy (blockMass R v) := by
  constructor
  · constructor
    · intro A hA B hB c d hc hd hcd
      refine ⟨(hA.1.smul hc).add (hB.1.smul hd), ?_⟩
      simp only [Matrix.trace_add, Matrix.trace_smul, hA.2, hB.2, ← add_smul, hcd, one_smul]
    · intro A hA B hB c d hc hd hcd
      let i₀ := Classical.choice (nonempty_blocks_of_trace R A hA.2)
      have h := (actual_pinching_gap_laws i₀).1.2 (embed_density R A hA.1 hA.2)
        (embed_density R B hB.1 hB.2) hc hd hcd
      have hlin : embed R (c • A + d • B) = c • embed R A + d • embed R B := by
        simp only [embed, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      simpa only [← hlin, embed_gain] using h
  · constructor
    · intro A hA ht
      let i₀ := Classical.choice (nonempty_blocks_of_trace R A ht)
      obtain ⟨hpos, htrace⟩ := embed_density R A hA ht
      rw [← embed_gain]
      exact (actual_pinching_gap_laws i₀).2 _ hpos htrace
    · intro v hv
      rw [← embed_gain, embed_projector]
      exact pure_block_pinching _ ((embedding_inner R v v).trans hv)


end Papers.arxiv_2611_30220.Pinching
