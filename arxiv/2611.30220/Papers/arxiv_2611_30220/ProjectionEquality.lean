/-
Copyright (c) 2026 the Omega Institute and Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.PinchingEqualityCases

/-!
# Lemma 5 for a finite orthogonal resolution

Ported from the Lean companion to arXiv:2611.30220v1.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.Pinching

open Matrix Representations
open scoped BigOperators ComplexOrder MatrixOrder

variable {X D : Type*} [Fintype X] [Fintype D] [DecidableEq D] (R : Resolution X D)

theorem recover_embed (A : Matrix D D ℂ) :
    (embedding R).conjTranspose * embed R A * embedding R = A := by
  simp only [embed, Matrix.mul_assoc, embedding_isometry, Matrix.mul_one]
  rw [← Matrix.mul_assoc, embedding_isometry, Matrix.one_mul]

theorem embed_injective : Function.Injective (embed R) := by
  intro A B h
  rw [← recover_embed R A, h, recover_embed]

theorem embed_rank (A : Matrix D D ℂ) : (embed R A).rank = A.rank := by
  apply le_antisymm ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))
  calc
    A.rank = ((embedding R).conjTranspose * embed R A * embedding R).rank := by rw [recover_embed]
    _ ≤ (embed R A).rank := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem support_iff (v : D → ℂ) (x : X) :
    (∀ k : X × D, k.1 ≠ x → (embedding R *ᵥ v) k = 0) ↔ R.P x *ᵥ v = v := by
  classical
  constructor
  · intro h
    have hsum := congrArg (fun M : Matrix D D ℂ ↦ M *ᵥ v) R.complete
    simp only [Matrix.sum_mulVec, Matrix.one_mulVec] at hsum
    rw [Finset.sum_eq_single x] at hsum
    · exact hsum
    · intro y _ hy
      exact funext fun j ↦ h (y,j) hy
    · simp
  · intro h
    rintro ⟨y,j⟩ hy
    change (R.P y *ᵥ v) j = 0
    conv_lhs => rw [← h, mulVec_mulVec, R.orthogonal y x hy, Matrix.zero_mulVec]
    rfl

theorem embed_mixture {I : Type*} [Fintype I] (w : I → ℝ) (A : I → Matrix D D ℂ) :
    embed R (∑ i, w i • A i) = ∑ i, w i • embed R (A i) := by
  simp only [embed, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

variable {I : Type*} [Fintype I]

include R in
private theorem mixture_block_index (w : I → ℝ) (hs : ∑ i, w i = 1)
    (v : I → D → ℂ) (hv : ∀ i, amplitude (v i) (v i) = 1) : Nonempty (X × D) := by
  have : Nonempty I := by
    by_contra! h
    have : IsEmpty I := h
    simp at hs
  let i := Classical.choice ‹Nonempty I›
  apply nonempty_blocks_of_trace R (projector (v i))
  simpa only [projector, Matrix.trace_vecMulVec, amplitude, dotProduct_comm] using hv i

private theorem embed_affine_equality [DecidableEq X] (w : I → ℝ) (v : I → D → ℂ) :
    (gain (∑ i, w i • projector (embedding R *ᵥ v i)) =
      ∑ i, w i * gain (projector (embedding R *ᵥ v i))) ↔
    pinchingGain R (∑ i, w i • projector (v i)) = ∑ i, w i * pinchingGain R (projector (v i)) := by
  unfold gain
  simp only [← embed_projector, ← embed_mixture, embed_gain]

/-- A zero-weight term places no restriction on its vector. -/
theorem pinching_equality_on_support (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (v : I → D → ℂ) (hv : ∀ i, amplitude (v i) (v i) = 1) :
    pinchingGain R (∑ i, w i • projector (v i)) = ∑ i, w i * pinchingGain R (projector (v i)) ↔
      (∀ i, 0 < w i → ∃ x, R.P x *ᵥ v i = v i) ∨
      (∃ k, 0 < w k ∧ ∀ i, 0 < w i → ∃ c : ℂ, v i = c • v k) := by
  classical
  let b := Classical.choice (mixture_block_index R w hs v hv)
  have coord := pinching_equality_iff b w hw hs (fun i ↦ embedding R *ᵥ v i)
    (fun i ↦ (embedding_inner R _ _).trans (hv i))
  rw [← embed_affine_equality, coord]
  have same (i k : I) : projector (embedding R *ᵥ v i) = projector (embedding R *ᵥ v k) ↔
      ∃ c : ℂ, v i = c • v k := by
    rw [← embed_projector, ← embed_projector, (embed_injective R).eq_iff]
    exact projector_eq_iff_collinear _ _ (hv i) (hv k)
  simp only [support_iff, same]

theorem rank_one_of_affine_equality (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (v : I → D → ℂ) (hv : ∀ i, amplitude (v i) (v i) = 1)
    (hpos : 0 < pinchingGain R (∑ i, w i • projector (v i)))
    (he : pinchingGain R (∑ i, w i • projector (v i)) =
      ∑ i, w i * pinchingGain R (projector (v i))) :
    (∑ i, w i • projector (v i)).rank = 1 := by
  classical
  let b := Classical.choice (mixture_block_index R w hs v hv)
  have hp : 0 < gain (∑ i, w i • projector (embedding R *ᵥ v i)) := by
    simpa only [gain, ← embed_projector, ← embed_mixture, embed_gain] using hpos
  have hr := rank_one_of_positive_gain_equality b w hw hs (fun i ↦ embedding R *ᵥ v i)
    (fun i ↦ (embedding_inner R _ _).trans (hv i)) hp ((embed_affine_equality R w v).mpr he)
  simpa only [← embed_projector, ← embed_mixture, embed_rank] using hr

/-- Lemma 5 for a normalized decomposition with strictly positive weights. -/
theorem lemma_five (w : I → ℝ) (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (v : I → D → ℂ) (hv : ∀ i, amplitude (v i) (v i) = 1) :
    let A := ∑ i, w i • projector (v i)
    let affine := pinchingGain R A = ∑ i, w i * pinchingGain R (projector (v i))
    (affine ↔ (∀ i, ∃ x, R.P x *ᵥ v i = v i) ∨ (∃ k, ∀ i, ∃ c : ℂ, v i = c • v k)) ∧
      (affine → 0 < pinchingGain R A → A.rank = 1) := by
  constructor
  · simpa only [hw, true_implies, true_and] using
      pinching_equality_on_support R w (fun i ↦ (hw i).le) hs v hv
  · intro he hpos
    exact rank_one_of_affine_equality R w (fun i ↦ (hw i).le) hs v hv hpos he

end Papers.arxiv_2611_30220.Pinching
