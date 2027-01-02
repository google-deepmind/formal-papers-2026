/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.LocalEdgeCountBasis
import Mathlib.Tactic

/-! # Uniform edge truncation from the selected ridge root count -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix SphericalDesign
open scoped Matrix.Norms.L2Operator

variable {p q : ℕ}
local notation "I" => Fin p ⊕ Fin q

/-- The smoothed edge contribution is bounded for every ordered ridge eigenbasis and
every evaluation level at or above the leading root. -/
def HasUniformEdgeTruncation (n : ℕ) (S : Matrix I I ℝ) (x y : ℝ)
    (dim : 0 < Fintype.card I) (τ η bnd : ℝ) : Prop :=
  ∀ (F : OrderedPencilBasis (ridgeCrossMatrix S) (ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y))
    (t : ℝ), F.root ⟨0,dim⟩ ≤ t →
      ‖smoothedEdgeTail n F.root (fun j ↦ edgeModeWeight S (F.basis j))
        (F.root ⟨0,dim⟩) τ η t‖ ≤ bnd

/-- A bound uniform in the basis and evaluation level also holds at any larger bound. -/
theorem HasUniformEdgeTruncation.mono {n : ℕ} {S : Matrix I I ℝ} {x y : ℝ}
    {dim : 0 < Fintype.card I} {τ η bnd bnd' : ℝ}
    (h : HasUniformEdgeTruncation n S x y dim τ η bnd) (hb : bnd ≤ bnd') :
    HasUniformEdgeTruncation n S x y dim τ η bnd' :=
  fun F t ht ↦ (h F t ht).trans hb

/-- The ratio-two local count for the selected roots gives the Lemma C.1 bound for
all ordered ridge eigenbases at once, including when the largest root is repeated. -/
theorem uniformEdgeTruncation_of_selectedLocalEdgeCount (n : ℕ) (S : Matrix I I ℝ) (x y : ℝ)
    (dim : 0 < Fintype.card I) (hn : 0 < n) (hS : S.PosSemidef) (hx : 0 < x) (hy : 0 < y)
    {η τ R₀ K ε : ℝ} (hη : 0 < η) (hητ : η ≤ τ) (hτR : τ < R₀/8) (hK : 0 ≤ K)
    (hc : HasLocalEdgeCount n (fun k ↦ selectedRidgeRoot x y k S)
      (selectedRidgeRoot x y ⟨0,dim⟩ S) η R₀ 2 K ((n:ℝ)^ε)) :
    HasUniformEdgeTruncation n S x y dim τ η (64*K*Real.sqrt τ+3*((n:ℝ)^(ε-1)/η)) := by
  intro F t ht
  have hcount := (F.hasLocalEdgeCount_iff_selected hS hx hy dim n η R₀ 2 K ((n:ℝ)^ε)).mpr hc
  have hbound := smoothedEdgeTail_norm_le_of_localCount hn F.root
    (fun j ↦ edgeModeWeight S (F.basis j)) hη hητ hτR hK (Real.rpow_nonneg (Nat.cast_nonneg n) ε)
    (fun j ↦ F.decreasing (show (⟨0,dim⟩ : Fin _) ≤ j from Nat.zero_le _))
    (ordered_edgeModeWeight_bounds hS hx.le hy.le F) hcount ht
  apply hbound.trans_eq
  rw [Real.rpow_sub_one (by exact_mod_cast hn.ne') ε]
  norm_num
  ring

end Papers.arxiv_2612_50207
