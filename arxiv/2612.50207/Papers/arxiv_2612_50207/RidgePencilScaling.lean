/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.DeletedGap
public import Papers.arxiv_2612_50207.PencilResidual
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.Tactic

/-! # Common scaling of the two matrices in the ridge pencil -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix Real Module

variable {d : Type*} [Fintype d] {B C : Matrix d d ℝ}

/-- A common positive scale preserves every root and rescales the entire normalized basis.
At a repeated root this specifies a compatible basis in the new pencil. -/
theorem OrderedPencilBasis.exists_scaled (F : OrderedPencilBasis C B) {c : ℝ} (hc : 0 < c) :
    ∃ G : OrderedPencilBasis (c • C) (c • B), G.root = F.root ∧
      ∀ j, G.basis j = (√c)⁻¹ • F.basis j := by
  classical
  let a := (√c)⁻¹
  have ha : IsUnit a := (inv_ne_zero (sqrt_pos.mpr hc).ne').isUnit
  let b := F.basis.isUnitSMul (fun _ ↦ ha)
  have hb (j) : b j = a • F.basis j := Basis.isUnitSMul_apply _ _
  have hscale : a * (c*a) = 1 := by
    calc
      _ = c * ((√c)⁻¹)^2 := by dsimp [a]; ring
      _ = 1 := by rw [inv_pow, sq_sqrt hc.le, mul_inv_cancel₀ hc.ne']
  refine ⟨⟨F.metric_pos.smul hc, b, F.root, F.decreasing, ?_, ?_⟩, rfl, hb⟩
  · intro i j
    simp only [hb, smul_mulVec, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      F.orth]
    split <;> simp_all [← mul_assoc]
  · intro j
    simp only [hb, smul_mulVec, mulVec_smul, F.eigen, smul_smul]
    congr 1
    ring

/-- Two normalized choices from a simple leading eigenspace differ only by a single sign. -/
theorem OrderedPencilBasis.leading_eq_sign [DecidableEq d] (F G : OrderedPencilBasis C B)
    (dim : 2 ≤ Fintype.card d)
    (hg : F.root ((1 : Fin 2).castLE dim) < F.root ((0 : Fin 2).castLE dim)) :
    let k := (0 : Fin 2).castLE dim
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ G.basis k = s • F.basis k := by
  intro k
  let j₂ := (1 : Fin 2).castLE dim
  let g := F.root k - F.root j₂
  have hsep (j) (hj : j ≠ k) : g ≤ |F.root j - F.root k| := by
    have hle : j₂ ≤ j := by
      change 1 ≤ j.val
      by_contra! h
      exact hj (Fin.ext (by change j.val = 0; omega))
    exact (sub_le_sub_left (F.decreasing hle) _).trans
      (by rw [abs_sub_comm]; exact le_abs_self _)
  let v := G.basis k
  have he : pencilResidual C B (F.root k) v = 0 := by
    simp only [v, pencilResidual, sub_mulVec, smul_mulVec, G.eigen, G.root_eq F, sub_self]
  obtain ⟨s, hs, hz⟩ := F.exists_sign_energy_le_residual k v (sub_pos.mpr hg) hsep
    (show (0:ℝ) ≤ 0 by rfl) (by simpa [v] using G.orth k k)
  refine ⟨s, hs, sub_eq_zero.mp ?_⟩
  by_contra hne
  have hp := F.metric_pos.dotProduct_mulVec_pos hne
  simp only [star_trivial] at hp
  dsimp only at hz
  exact hp.not_ge (hz.trans (by rw [he]; simp))

variable {p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "M" => Matrix I I ℝ

/-- The cross matrix and the metric scale together when the Gram matrix and both
penalties are multiplied by the same scalar. -/
theorem ridgePencil_smul (S : M) (x y c : ℝ) :
    ridgeCrossMatrix (c • S) = c • ridgeCrossMatrix S ∧
    ridgeMatrix (c • S).toBlocks₁₁ (c • S).toBlocks₂₂ (c*x) (c*y) =
      c • ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y := by
  constructor
  · ext (i|i) (j|j) <;> simp [ridgeCrossMatrix, toBlocks₁₂, toBlocks₂₁]
  · ext (i|i) (j|j) <;> simp [ridgeMatrix, toBlocks₁₁, toBlocks₂₂, mul_add, mul_assoc]

/-- A basis of the scaled ridge pencil can match every selected unscaled direction,
including within repeated eigenspaces. -/
theorem exists_scaled_ridgeBasis (S : M) (hS : S.PosSemidef) {x y c : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hc : 0 < c) :
    ∃ G : OrderedPencilBasis (ridgeCrossMatrix (c • S))
      (ridgeMatrix (c • S).toBlocks₁₁ (c • S).toBlocks₂₂ (c*x) (c*y)),
      (∀ j, G.root j = selectedRidgeRoot x y j S) ∧
      ∀ j, G.basis j = (√c)⁻¹ • selectedRidgeDirection x y j S := by
  obtain ⟨F, hr, hw⟩ := selectedRidgeBasis_spec S hS hx hy
  obtain ⟨G, hGr, hGw⟩ := F.exists_scaled hc
  rw [(ridgePencil_smul S x y c).1, (ridgePencil_smul S x y c).2]
  exact ⟨G, fun j ↦ (congrFun hGr j).trans (hr j), fun j ↦ (hGw j).trans (by rw [hw])⟩

/-- Every ordered signed root, with its multiplicity, is unchanged under common scaling. -/
theorem selectedRidgeRoot_smul (S : M) (hS : S.PosSemidef) {x y c : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hc : 0 < c) (j : Fin (Fintype.card I)) :
    selectedRidgeRoot (c*x) (c*y) j (c • S) = selectedRidgeRoot x y j S := by
  obtain ⟨G, hr, _⟩ := exists_scaled_ridgeBasis S hS hx hy hc
  obtain ⟨F, hFr, _⟩ := selectedRidgeBasis_spec (c • S) (hS.smul hc.le) (mul_pos hc hx)
    (mul_pos hc hy)
  exact (hFr j).symm.trans ((congrFun (F.root_eq G) j).trans (hr j))

/-- Even for independently selected bases, both blocks of a simple leading direction
transform by the same sign and the inverse square root of the common scale. -/
theorem selectedRidgeDirection_smul_of_gap (S : M) (hS : S.PosSemidef)
    (dim : 2 ≤ Fintype.card I) {x y c : ℝ} (hx : 0 < x) (hy : 0 < y) (hc : 0 < c)
    (hg : 0 < leadingRidgeGap dim x y S) :
    let k := (0 : Fin 2).castLE dim
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ selectedRidgeDirection (c*x) (c*y) k (c • S) =
      (s*(√c)⁻¹) • selectedRidgeDirection x y k S := by
  intro k
  obtain ⟨G, hr, hw⟩ := exists_scaled_ridgeBasis S hS hx hy hc
  obtain ⟨F, _, hFw⟩ := selectedRidgeBasis_spec (c • S) (hS.smul hc.le) (mul_pos hc hx)
    (mul_pos hc hy)
  obtain ⟨s, hs, he⟩ := G.leading_eq_sign F dim (by simpa only [hr] using (sub_pos.mp hg))
  exact ⟨s, hs, (hFw k).symm.trans (he.trans (by rw [hw, smul_smul]))⟩

end Papers.arxiv_2612_50207
