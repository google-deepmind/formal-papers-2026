/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.DeletedRoots
public import Papers.arxiv_2612_50207.FittedRowTail
public import Papers.arxiv_2612_50207.MeasurableSelection
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! # Measurable ordered generalized eigenvectors

The ordered roots, the normalization equations, and the eigenvector equations define
a closed relation in the entries of the pencil and the proposed spectral data.
A single measurable selection fixes all signs and choices at repeated roots.
-/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix MeasureTheory Set WithLp Module

variable {d : Type*} [Fintype d]
local notation "J" => Fin (Fintype.card d)
local notation "K" => J ⊕ (J × d)
local notation "M" => Matrix d d ℝ

/-- Pairs of matrices with the coordinates of an ordered generalized eigenbasis. -/
def spectralGraph : Set ((M × M) × (K → ℝ)) :=
  {z | let r := fun i ↦ z.2 (Sum.inl i)
       let w := fun i a ↦ z.2 (Sum.inr (i, a))
       Antitone r ∧ (∀ i j, w i ⬝ᵥ (z.1.2 *ᵥ w j) = if i = j then 1 else 0) ∧
         ∀ i, z.1.1 *ᵥ w i = r i • (z.1.2 *ᵥ w i)}

theorem spectralGraph_closed : IsClosed (spectralGraph (d := d)) := by
  classical
  simp only [spectralGraph, ofPred_and]
  apply IsClosed.inter
  · change IsClosed {z : (M × M) × (K → ℝ) | ∀ i j : J, i ≤ j →
      z.2 (Sum.inl j) ≤ z.2 (Sum.inl i)}
    simp only [ofPred_forall]
    apply isClosed_iInter; intro i
    apply isClosed_iInter; intro j
    apply isClosed_iInter; intro _
    exact isClosed_le ((continuous_apply _).comp continuous_snd)
      ((continuous_apply _).comp continuous_snd)
  apply IsClosed.inter
  · change IsClosed {z : (M × M) × (K → ℝ) | ∀ i j : J,
        (fun a ↦ z.2 (Sum.inr (i,a))) ⬝ᵥ (z.1.2 *ᵥ (fun a ↦ z.2 (Sum.inr (j,a)))) =
        if i = j then 1 else 0}
    simp only [ofPred_forall]
    apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro j
    apply isClosed_eq _ continuous_const
    simp only [dotProduct, mulVec]
    fun_prop
  · change IsClosed {z : (M × M) × (K → ℝ) | ∀ i : J,
        z.1.1 *ᵥ (fun a ↦ z.2 (Sum.inr (i,a))) =
        z.2 (Sum.inl i) • (z.1.2 *ᵥ (fun a ↦ z.2 (Sum.inr (i,a))))}
    simp only [ofPred_forall]
    apply isClosed_iInter
    intro i
    apply isClosed_eq <;> apply continuous_pi <;> intro a <;>
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] <;> fun_prop

local instance : BorelSpace (M × M) :=
  inferInstanceAs (BorelSpace ((d → d → ℝ) × (d → d → ℝ)))

/-- Measurable choice of ordered roots and eigenvectors for the pencil. -/
noncomputable def pencilCoordinates : M × M → K → ℝ :=
  (exists_measurable_selection_of_isClosed (spectralGraph_closed (d := d))).choose

private theorem measurable_pencilCoordinates : Measurable (pencilCoordinates (d := d)) :=
  (exists_measurable_selection_of_isClosed spectralGraph_closed).choose_spec.1

private theorem pencilCoordinates_spec {C B : M} (F : OrderedPencilBasis C B) :
    ((C, B), pencilCoordinates (C, B)) ∈ spectralGraph := by
  apply (exists_measurable_selection_of_isClosed spectralGraph_closed).choose_spec.2
  exact ⟨Sum.elim F.root (fun ij ↦ F.basis ij.1 ij.2), F.decreasing, F.orth, F.eigen⟩

variable {n p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "Smat" => Matrix I I ℝ
local notation "R" => Fin (Fintype.card I)

/-- The two matrices of the ridge pencil for a joint Gram matrix. -/
noncomputable def ridgePencil (x y : ℝ) (S : Smat) :=
  (ridgeCrossMatrix S, ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y)

private theorem measurable_ridgePencil (x y : ℝ) : Measurable (ridgePencil (p := p) (q := q) x y) := by
  apply Measurable.prodMk <;> apply Measurable.of_eval <;> intro a <;>
    apply Measurable.of_eval <;> intro b <;> cases a <;> cases b <;>
    simp [ridgeCrossMatrix, ridgeMatrix, toBlocks₁₁, toBlocks₂₂, toBlocks₁₂, toBlocks₂₁] <;> fun_prop

/-- The kth signed root, in decreasing order, as a function of the joint Gram matrix. -/
noncomputable def selectedRidgeRoot (x y : ℝ) (k : R) (S : Smat) : ℝ :=
  pencilCoordinates (ridgePencil x y S) (Sum.inl k)

/-- The kth direction from the same joint choice of an ordered eigenbasis. -/
noncomputable def selectedRidgeDirection (x y : ℝ) (k : R) (S : Smat) : I → ℝ :=
  fun a ↦ pencilCoordinates (ridgePencil x y S) (Sum.inr (k, a))

theorem measurable_selectedRidgeRoot (x y : ℝ) (k : R) :
    Measurable (selectedRidgeRoot x y k) :=
  (measurable_pi_apply _).comp (measurable_pencilCoordinates.comp (measurable_ridgePencil x y))

theorem measurable_selectedRidgeDirection (x y : ℝ) (k : R) :
    Measurable (selectedRidgeDirection x y k) :=
  .of_eval fun a ↦ (measurable_pi_apply (Sum.inr (k, a))).comp
    (measurable_pencilCoordinates.comp (measurable_ridgePencil x y))

/-- The measurable selection gives the ordered roots and directions whenever the pencil
admits a complete ordered basis, including at zero penalties with definite marginals. -/
theorem selectedRidgeBasis_spec_of_basis (S : Smat) {x y : ℝ}
    (F : OrderedPencilBasis (ridgeCrossMatrix S) (ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y)) :
    ∃ G : OrderedPencilBasis (ridgeCrossMatrix S) (ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y),
      (∀ k, G.root k = selectedRidgeRoot x y k S) ∧
      ∀ k, G.basis k = selectedRidgeDirection x y k S := by
  classical
  let B := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y
  let w := fun k ↦ selectedRidgeDirection x y k S
  let r := fun k ↦ selectedRidgeRoot x y k S
  obtain ⟨hr, ho, he⟩ := pencilCoordinates_spec F
  change Antitone r at hr
  change ∀ i j, w i ⬝ᵥ (B *ᵥ w j) = if i = j then 1 else 0 at ho
  change ∀ i, ridgeCrossMatrix S *ᵥ w i = r i • (B *ᵥ w i) at he
  have hli : LinearIndependent ℝ w := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have h := congrArg (fun v ↦ w i ⬝ᵥ (B *ᵥ v)) hc
    simpa [mulVec_sum, mulVec_smul, dotProduct_sum, dotProduct_smul, ho, mul_ite] using h
  let b := basisOfLinearIndependentOfCardEqFinrank' w hli (by simp [finrank_fintype_fun_eq_card])
  have hb : ⇑b = w := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  exact ⟨⟨F.metric_pos, b, r, hr, by simpa only [hb] using ho, by simpa only [hb] using he⟩,
    fun _ ↦ rfl, fun k ↦ congrFun hb k⟩

/-- For every positive semidefinite joint Gram and positive penalties, the selected
coordinates are exactly a complete ordered, ridge-orthonormal generalized eigenbasis. -/
theorem selectedRidgeBasis_spec (S : Smat) (hS : S.PosSemidef) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    ∃ F : OrderedPencilBasis (ridgeCrossMatrix S) (ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y),
      (∀ k, F.root k = selectedRidgeRoot x y k S) ∧
      ∀ k, F.basis k = selectedRidgeDirection x y k S :=
  selectedRidgeBasis_spec_of_basis S (orderedRidgeBasis S hS hx hy)

/-- The full-sample direction is a measurable function of the Gram of the observation columns. -/
theorem measurable_fullRidgeDirection (x y : ℝ) (k : R) :
    Measurable (fun z : I → EuclideanSpace ℝ (Fin n) ↦
      selectedRidgeDirection x y k (empiricalGram (viewData z id))) :=
  (measurable_selectedRidgeDirection x y k).comp measurable_jointGram

/-- The selector takes just the retained rows, with the original covariance divisor n. -/
noncomputable def retainedRidgeDirection (s : Finset (Fin n)) (x y : ℝ) (k : R)
    (z : s → EuclideanSpace ℝ I) : I → ℝ :=
  selectedRidgeDirection x y k (retainedGram s (fun i ↦ ofLp (z i)) id)

theorem measurable_retainedRidgeDirection (s : Finset (Fin n)) (x y : ℝ) (k : R) :
    Measurable (retainedRidgeDirection s x y k) := by
  apply (measurable_selectedRidgeDirection x y k).comp
  apply Measurable.of_eval
  intro a
  apply Measurable.of_eval
  intro b
  change Measurable (fun z : s → EuclideanSpace ℝ I ↦
    (n : ℝ)⁻¹ * ∑ i, z i a * z i b)
  fun_prop

theorem fullRidgeDirection_normalized (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (k : R)
    (z : I → EuclideanSpace ℝ (Fin n)) :
    ridgeFitNormSq (selectedRidgeDirection x y k) x y z = 1 := by
  obtain ⟨F, _, hw⟩ := selectedRidgeBasis_spec _ (empiricalGram_posSemidef (viewData z id)) hx hy
  have h := F.orth k k
  simp only [hw k, ite_true, eq_self] at h
  exact h

theorem retainedRidgeDirection_normalized (s : Finset (Fin n)) (x y : ℝ) (hx : 0 < x)
    (hy : 0 < y) (k : R) (z : s → EuclideanSpace ℝ I) :
    let w := retainedRidgeDirection s x y k z
    w ⬝ᵥ (retainedRidgeMatrix s z x y *ᵥ w) = 1 := by
  obtain ⟨F, _, hw⟩ := selectedRidgeBasis_spec _
    (retainedGram_posSemidef s (fun i ↦ ofLp (z i)) id) hx hy
  have h := F.orth k k
  simp only [hw k, ite_true, eq_self] at h
  exact h

end Papers.arxiv_2612_50207
