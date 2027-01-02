/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.DeletedRayleigh
public import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Ordered roots of a symmetric definite pencil

In the inner product defined by B, the operator B⁻¹C is symmetric. Its spectral
theorem supplies a complete B-orthonormal eigenbasis in decreasing order.
The max–min comparison uses the dimension of the intersection of two subspaces.
-/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix Submodule Module

variable {d : Type*} [Fintype d]
local notation "N" => Fintype.card d

/-- A complete basis of generalized eigenvectors, ordered by decreasing root.
The index starts at zero and includes multiplicities. -/
structure OrderedPencilBasis (C B : Matrix d d ℝ) where
  metric_pos : B.PosDef
  /-- Generalized eigenvectors in decreasing order of the roots. -/
  basis : Basis (Fin N) ℝ (d → ℝ)
  /-- Generalized eigenvalues with multiplicity. -/
  root : Fin N → ℝ
  decreasing : Antitone root
  orth : ∀ k l, basis k ⬝ᵥ (B *ᵥ basis l) = if k = l then 1 else 0
  eigen : ∀ k, C *ᵥ basis k = root k • (B *ᵥ basis k)

namespace OrderedPencilBasis

/-- The generalized spectral theorem for real symmetric C and positive definite B. -/
noncomputable def ofPosDef (C B : Matrix d d ℝ) (hC : C.IsHermitian) (hB : B.PosDef) :
    OrderedPencilBasis C B := by
  classical
  letI := B.toNormedAddCommGroup hB
  letI := (B.toNormedAddCommGroup hB).toSeminormedAddCommGroup
  letI := B.toInnerProductSpace hB.posSemidef
  let T := (B⁻¹ * C).mulVecLin
  have hinner (u v : d → ℝ) : inner ℝ u v = u ⬝ᵥ (B *ᵥ v) := by
    change (B *ᵥ v) ⬝ᵥ star u = _
    rw [star_trivial, dotProduct_comm]
  have hcancel (v : d → ℝ) : B *ᵥ T v = C *ᵥ v := by
    change B *ᵥ ((B⁻¹ * C) *ᵥ v) = _
    rw [mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv B (B.isUnit_iff_isUnit_det.mp hB.isUnit),
      one_mul]
  have hflip (A : Matrix d d ℝ) (hA : A.IsHermitian) (u v : d → ℝ) :
      u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
    have ht : Aᵀ = A := by simpa only [conjTranspose_eq_transpose_of_trivial] using hA.eq
    simpa only [ht] using dotProduct_transpose_mulVec A u v
  have hs : @LinearMap.IsSymmetric ℝ (d → ℝ) _ (B.toNormedAddCommGroup hB).toSeminormedAddCommGroup
      (B.toInnerProductSpace hB.posSemidef) T := by
    intro u v
    rw [hinner, hinner, hflip B hB.isHermitian (T u) v, hcancel, hcancel, hflip C hC]
  have hn : finrank ℝ (d → ℝ) = N := finrank_fintype_fun_eq_card ℝ
  let b := hs.eigenvectorBasis hn
  refine ⟨hB, b.toBasis, hs.eigenvalues hn, hs.eigenvalues_antitone hn, ?_, ?_⟩
  · intro k l
    change b k ⬝ᵥ (B *ᵥ b l) = _
    rw [← hinner]
    exact orthonormal_iff_ite.mp b.orthonormal k l
  · intro k
    change C *ᵥ b k = _ • (B *ᵥ b k)
    rw [← hcancel, hs.apply_eigenvectorBasis hn k, mulVec_smul]
    rfl

variable {C B : Matrix d d ℝ}

/-- Embedding of the indices up to and including k. -/
def headIndex (k : Fin N) : Fin (k.val + 1) ↪ Fin N :=
  ⟨fun a ↦ ⟨a.val, by omega⟩, fun a b h ↦ Fin.ext (congrArg (Fin.val (n := N)) h)⟩

private def tailIndex (k : Fin N) : Fin (N - k.val) ↪ Fin N :=
  ⟨fun a ↦ ⟨k.val + a.val, by omega⟩, fun a b h ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩

/-- The first k+1 basis vectors, including the one with root indexed by k. -/
noncomputable def leading (F : OrderedPencilBasis C B) (k : Fin N) (a : Fin (k.val + 1)) : d → ℝ :=
  F.basis (headIndex k a)

/-- The first k+1 directions retain their original indices in the ordered basis. -/
theorem leading_eq_basis (F : OrderedPencilBasis C B) (k : Fin N) (a : Fin (k.val + 1)) :
    F.leading k a = F.basis ⟨a.val, by have := k.isLt; omega⟩ := by rfl

theorem leading_orth (F : OrderedPencilBasis C B) (k : Fin N) (a b : Fin (k.val + 1)) :
    F.leading k a ⬝ᵥ (B *ᵥ F.leading k b) = if a = b then 1 else 0 := by
  simp only [leading, F.orth, EmbeddingLike.apply_eq_iff_eq]

private theorem span_finrank (F : OrderedPencilBasis C B) {m : ℕ} (e : Fin m ↪ Fin N) :
    finrank ℝ (span ℝ (Set.range (fun a ↦ F.basis (e a)))) = m := by
  simpa only [Function.comp_def, Fintype.card_fin] using
    finrank_span_eq_card (F.basis.linearIndependent.comp e e.injective)

theorem leading_finrank (F : OrderedPencilBasis C B) (k : Fin N) :
    finrank ℝ (span ℝ (Set.range (F.leading k))) = k.val + 1 := F.span_finrank (headIndex k)

/-- On a span of eigenvectors the quotient is between the smallest and largest selected roots. -/
private theorem quotient_on_span (F : OrderedPencilBasis C B) {m : ℕ} (e : Fin m ↪ Fin N)
    {l u : ℝ} (hl : ∀ a, l ≤ F.root (e a)) (hu : ∀ a, F.root (e a) ≤ u)
    (v : d → ℝ) (hspan : v ∈ span ℝ (Set.range (fun a ↦ F.basis (e a)))) (hv : v ≠ 0) :
    l ≤ generalizedRayleighQuotient C B v ∧ generalizedRayleighQuotient C B v ≤ u := by
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun ℝ).mp hspan
  let w := fun a ↦ F.basis (e a)
  let z := ∑ a, c a • w a
  have horth (a b : Fin m) : w a ⬝ᵥ (B *ᵥ w b) = if a = b then 1 else 0 := by
    simp only [w, F.orth, EmbeddingLike.apply_eq_iff_eq]
  have heig (a : Fin m) : C *ᵥ w a = F.root (e a) • (B *ᵥ w a) := F.eigen _
  have hden : z ⬝ᵥ (B *ᵥ z) = ∑ a, (c a)^2 := by
    simp [z, mulVec_sum, mulVec_smul, sum_dotProduct, dotProduct_sum,
      smul_dotProduct, dotProduct_smul, horth, mul_ite, sq]
  have hnum : z ⬝ᵥ (C *ᵥ z) = ∑ a, F.root (e a) * (c a)^2 := by
    simp [z, mulVec_sum, mulVec_smul, heig, sum_dotProduct, dotProduct_sum,
      smul_dotProduct, dotProduct_smul, horth, mul_ite, sq, mul_comm, mul_assoc]
  have hp : 0 < z ⬝ᵥ (B *ᵥ z) := by simpa only [star_trivial] using F.metric_pos.dotProduct_mulVec_pos hv
  change l ≤ (z ⬝ᵥ (C *ᵥ z)) / _ ∧ (z ⬝ᵥ (C *ᵥ z)) / _ ≤ u
  rw [le_div_iff₀ hp, div_le_iff₀ hp, hden, hnum, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right (hl a) (sq_nonneg _),
    Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right (hu a) (sq_nonneg _)⟩

/-- Courant–Fischer in trial-space form. The leading span attains the lower bound,
and every subspace of dimension at least k+1 contains a nonzero vector below or at it. -/
theorem courantFischer (F : OrderedPencilBasis C B) (k : Fin N) :
    (∀ v ∈ span ℝ (Set.range (F.leading k)), v ≠ 0 → F.root k ≤ generalizedRayleighQuotient C B v) ∧
    (∀ V : Submodule ℝ (d → ℝ), k.val + 1 ≤ finrank ℝ V →
      ∃ v ∈ V, v ≠ 0 ∧ generalizedRayleighQuotient C B v ≤ F.root k) := by
  have hk := k.isLt
  let first : Fin N := ⟨0, by omega⟩
  let last : Fin N := ⟨N - 1, by omega⟩
  constructor
  · intro v hv hn
    exact (F.quotient_on_span (headIndex k) (fun a ↦ F.decreasing (show headIndex k a ≤ k by
      change a.val ≤ k.val; omega)) (fun a ↦ F.decreasing (show first ≤ headIndex k a from Nat.zero_le _))
      v hv hn).1
  · intro V hV
    let e := tailIndex k
    let W := span ℝ (Set.range (fun a ↦ F.basis (e a)))
    have hW : finrank ℝ W = N - k.val := F.span_finrank e
    have hn : V ⊓ W ≠ ⊥ := by
      intro hbot
      have h := Submodule.finrank_add_finrank_le_of_disjoint (disjoint_iff.mpr hbot)
      rw [hW, finrank_fintype_fun_eq_card] at h
      omega
    obtain ⟨v, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    refine ⟨v, hv.1, hne, (F.quotient_on_span e (l := F.root last) ?_ ?_ v hv.2 hne).2⟩
    · intro a
      apply F.decreasing
      change k.val + a.val ≤ N - 1
      omega
    · intro a
      exact F.decreasing (show k ≤ e a from Nat.le_add_right _ _)

/-- Two trial-space comparisons, allowing different error bounds on the two leading spans. -/
theorem compare {C' B' : Matrix d d ℝ} (F : OrderedPencilBasis C B)
    (D : OrderedPencilBasis C' B') (k : Fin N) {ε η : ℝ}
    (hf : ∀ v ∈ span ℝ (Set.range (F.leading k)), v ≠ 0 →
      |generalizedRayleighQuotient C' B' v - generalizedRayleighQuotient C B v| ≤ ε)
    (hd : ∀ v ∈ span ℝ (Set.range (D.leading k)), v ≠ 0 →
      |generalizedRayleighQuotient C' B' v - generalizedRayleighQuotient C B v| ≤ η) :
    F.root k - ε ≤ D.root k ∧ D.root k ≤ F.root k + η := by
  constructor
  · obtain ⟨v, hv, hn, hD⟩ := (D.courantFischer k).2 _ (F.leading_finrank k).ge
    have hF := (F.courantFischer k).1 v hv hn
    linarith only [hD, hF, (abs_le.mp (hf v hv hn)).1]
  · obtain ⟨v, hv, hn, hF⟩ := (F.courantFischer k).2 _ (D.leading_finrank k).ge
    have hD := (D.courantFischer k).1 v hv hn
    linarith only [hD, hF, (abs_le.mp (hd v hv hn)).2]

/-- The ordered roots are independent of the eigenbasis, including at ties. -/
theorem root_eq (F D : OrderedPencilBasis C B) : F.root = D.root := by
  funext k
  have h := F.compare D k (ε := 0) (η := 0) (by simp) (by simp)
  exact le_antisymm (by simpa using h.1) (by simpa using h.2)

end OrderedPencilBasis
end Papers.arxiv_2612_50207
