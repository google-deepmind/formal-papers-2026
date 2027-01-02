/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.DeletedGap
public import Papers.arxiv_2612_50207.WhitenedRidgePencil
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

/-! # Perturbation of ordered roots under whitening -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix WithLp Module
open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Whitening transports the chosen generalized eigenbasis to a Euclidean orthonormal
eigenbasis with the same roots. Applying the inverse square root recovers each fitted vector. -/
theorem OrderedPencilBasis.exists_whitened_with_basis {C B : Matrix d d ℝ}
    (F : OrderedPencilBasis C B) :
    let W := CFC.sqrt B⁻¹
    ∃ G : OrderedPencilBasis (W * C * W) 1, G.root = F.root ∧
      (∀ k, G.basis k = (W * B) *ᵥ F.basis k) ∧ ∀ k, W *ᵥ G.basis k = F.basis k := by
  intro W
  let V := W * B
  have hW : W * W = B⁻¹ := CFC.sqrt_mul_sqrt_self _ F.metric_pos.posSemidef.inv.nonneg
  have hWV : W * V = 1 := by
    rw [show W * V = (W * W) * B by dsimp [V]; rw [Matrix.mul_assoc], hW]
    exact nonsing_inv_mul _ (B.isUnit_iff_isUnit_det.mp F.metric_pos.isUnit)
  have hWT : Wᵀ = W := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (CFC.sqrt_nonneg B⁻¹).posSemidef.isHermitian.eq
  have hBT : Bᵀ = B := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using F.metric_pos.isHermitian.eq
  have hV : Vᵀ * V = B := by
    calc
      Vᵀ * V = B * (W * V) := by
        rw [show Vᵀ = B * W by simp [V, transpose_mul, hWT, hBT], Matrix.mul_assoc]
      _ = B := by rw [hWV, mul_one]
  let w := fun k ↦ V *ᵥ F.basis k
  have horth i j : w i ⬝ᵥ w j = if i = j then 1 else 0 := by
    calc
      w i ⬝ᵥ w j = F.basis i ⬝ᵥ (Vᵀ *ᵥ w j) := by
        rw [dotProduct_transpose_mulVec, dotProduct_comm]
      _ = _ := by simpa only [w, mulVec_mulVec, hV] using F.orth i j
  have hli : LinearIndependent ℝ w := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha k
    have h := congrArg (fun v ↦ w k ⬝ᵥ v) ha
    simpa [dotProduct_sum, dotProduct_smul, horth, mul_ite] using h
  let b := basisOfLinearIndependentOfCardEqFinrank' w hli (by simp [finrank_fintype_fun_eq_card])
  have hb : ⇑b = w := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  refine ⟨⟨PosDef.one, b, F.root, F.decreasing, ?_, ?_⟩, rfl, fun k ↦ congrFun hb k, ?_⟩
  · simpa only [one_mulVec, hb] using horth
  · intro k
    rw [hb, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, show W *ᵥ w k = F.basis k by
      change W *ᵥ (V *ᵥ F.basis k) = _; rw [mulVec_mulVec, hWV, one_mulVec], F.eigen, mulVec_smul]
    simp only [w, V, mulVec_mulVec]
  · intro k
    change W *ᵥ b k = _
    rw [hb]
    change W *ᵥ (V *ᵥ F.basis k) = _
    rw [mulVec_mulVec, hWV, one_mulVec]

/-- A definite pencil and its symmetric whitening have the same ordered roots,
including multiplicities. -/
theorem OrderedPencilBasis.exists_whitened {C B : Matrix d d ℝ} (F : OrderedPencilBasis C B) :
    let W := CFC.sqrt B⁻¹
    ∃ G : OrderedPencilBasis (W * C * W) 1, G.root = F.root := by
  obtain ⟨G, hr, _⟩ := F.exists_whitened_with_basis
  exact ⟨G, hr⟩

private theorem abs_rayleigh_sub_le (A D : Matrix d d ℝ) (v : d → ℝ) (hv : v ≠ 0) :
    |generalizedRayleighQuotient A 1 v - generalizedRayleighQuotient D 1 v| ≤ ‖A-D‖ := by
  let z := toLp 2 v
  have hz : 0 < ‖z‖ ^ 2 := by
    apply sq_pos_of_pos
    exact norm_pos_iff.mpr (fun h ↦ hv (congrArg ofLp h))
  rw [generalizedRayleighQuotient, generalizedRayleighQuotient, one_mulVec, ← sub_div,
    ← dotProduct_sub, ← sub_mulVec, dot_self_eq_normSq, abs_div, abs_of_nonneg hz.le,
    div_le_iff₀ hz]
  calc
    _ = |⟪z, toEuclideanCLM (𝕜 := ℝ) (A-D) z⟫| :=
      congrArg abs (inner_toEuclideanCLM (A-D) z z).symm
    _ ≤ ‖z‖ * ‖toEuclideanCLM (𝕜 := ℝ) (A-D) z‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖z‖ * (‖A-D‖ * ‖z‖) :=
      mul_le_mul_of_nonneg_left ((toEuclideanCLM (𝕜 := ℝ) (A-D)).le_opNorm z) (norm_nonneg z)
    _ = _ := by dsimp [z]; ring

/-- Weyl's perturbation bound for every ordered eigenvalue, using the
Courant–Fischer comparison already proved for the pencil. -/
theorem OrderedPencilBasis.root_sub_le_opNorm {A D : Matrix d d ℝ}
    (F : OrderedPencilBasis A 1) (G : OrderedPencilBasis D 1) (k : Fin (Fintype.card d)) :
    |F.root k - G.root k| ≤ ‖A-D‖ := by
  have h := G.compare F k (ε := ‖A-D‖) (η := ‖A-D‖)
    (fun v _ hv ↦ abs_rayleigh_sub_le A D v hv) (fun v _ hv ↦ abs_rayleigh_sub_le A D v hv)
  exact abs_le.mpr ⟨by linarith only [h.1], by linarith only [h.2]⟩

variable {p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "N" => Fintype.card I

/-- Every ordered ridge root changes by at most the operator norm of the change
in the whitened pencil. A spectral gap is unnecessary. -/
theorem selectedRidgeRoot_sub_le_whitened (S : Matrix I I ℝ) (hS : S.PosSemidef)
    {x y x' y' : ℝ} (hx : 0 < x) (hy : 0 < y) (hx' : 0 < x') (hy' : 0 < y')
    (k : Fin N) :
    |selectedRidgeRoot x y k S - selectedRidgeRoot x' y' k S| ≤
      ‖whitenedRidgePencil S x y - whitenedRidgePencil S x' y'‖ := by
  obtain ⟨F, hr, _⟩ := selectedRidgeBasis_spec S hS hx hy
  obtain ⟨G, hr', _⟩ := selectedRidgeBasis_spec S hS hx' hy'
  obtain ⟨U, hU⟩ := F.exists_whitened
  obtain ⟨V, hV⟩ := G.exists_whitened
  have bound := U.root_sub_le_opNorm V k
  rw [hU, hV, hr, hr'] at bound
  exact bound

/-- Perturbing the penalties changes the leading sample gap by at most twice
the operator norm of the change in the whitened pencil. -/
theorem leadingRidgeGap_sub_le_whitened (S : Matrix I I ℝ) (hS : S.PosSemidef)
    {x y x' y' : ℝ} (hx : 0 < x) (hy : 0 < y) (hx' : 0 < x') (hy' : 0 < y')
    (dim : 2 ≤ N) :
    |leadingRidgeGap dim x y S - leadingRidgeGap dim x' y' S| ≤
      2 * ‖whitenedRidgePencil S x y - whitenedRidgePencil S x' y'‖ := by
  let z (j : Fin 2) := selectedRidgeRoot x y (j.castLE dim) S -
    selectedRidgeRoot x' y' (j.castLE dim) S
  have hz j : |z j| ≤ ‖whitenedRidgePencil S x y - whitenedRidgePencil S x' y'‖ :=
    selectedRidgeRoot_sub_le_whitened S hS hx hy hx' hy' _
  rw [show leadingRidgeGap dim x y S - leadingRidgeGap dim x' y' S = z 0 - z 1 by
    dsimp [leadingRidgeGap, z]; ring, two_mul]
  exact (abs_sub _ _).trans (add_le_add (hz 0) (hz 1))

end Papers.arxiv_2612_50207
