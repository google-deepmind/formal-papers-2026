/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.EdgeTruncationGrid
public import Papers.arxiv_2612_50207.EdgeTruncationSum
public import Papers.arxiv_2612_50207.EdgeModeWeights
import Mathlib.Tactic

/-! # Truncating the smoothed trace at the upper edge (Lemma C.1) -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix Set SphericalDesign
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι]
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- The local count in Lemma C.1. The center and the grid may depend on the sample.
Each occurrence of a repeated eigenvalue contributes one to the count. -/
def HasLocalEdgeCount (n : ℕ) (d : ι → ℝ) (s η R₀ b C E : ℝ) : Prop :=
  ∃ (e : ℝ) (G : EdgeRadiusGrid η R₀ b), |s-e| ≤ η ∧
    ∀ j, ((Finset.univ.filter fun i ↦ |d i-e| ≤ G.radius j).card : ℝ) ≤
      C*n*(G.radius j * Real.sqrt (G.radius j)) + E

/-- The part of the normalized smoothed trace from roots within τ of s, with the
positive sign used in equation (sm-tail). Here s is an upper bound on all roots. -/
noncomputable def smoothedEdgeTail (n : ℕ) (d : ι → ℝ) (V : ι → Two)
    (s τ η t : ℝ) : Two :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.univ.filter (fun i ↦ s-d i ≤ τ),
    smoothedInverseWeight η (t-d i) • V i

/-- The operator norms attained as the evaluation level ranges over [s,∞). -/
noncomputable def smoothedEdgeTailNorms (n : ℕ) (d : ι → ℝ) (V : ι → Two)
    (s τ η : ℝ) : Set ℝ :=
  (fun t ↦ ‖smoothedEdgeTail n d V s τ η t‖) '' Ici s

/-- Finite-sample form of Lemma C.1. Only the count on the supplied grid is required.
The constants are independent of n, the evaluation level t and the cutoff τ. -/
theorem smoothedEdgeTail_norm_le_of_localCount {n : ℕ} (hn : 0 < n)
    (d : ι → ℝ) (V : ι → Two) {s η τ R₀ b C E : ℝ} (hη : 0 < η)
    (hητ : η ≤ τ) (hτ : τ < R₀/8) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hs : ∀ i, d i ≤ s) (hV : ∀ i, (V i).PosSemidef ∧ (V i).trace ≤ 1)
    (hc : HasLocalEdgeCount n d s η R₀ b C E) {t : ℝ} (ht : s ≤ t) :
    ‖smoothedEdgeTail n d V s τ η t‖ ≤
      8*(C*((2*b)*Real.sqrt (2*b)))*Real.sqrt τ + 3*E/(n*η) := by
  obtain ⟨e,G,hse,hcount⟩ := hc
  let Δ := fun i ↦ s-d i
  let f := fun i ↦ smoothedInverseWeight η (t-d i)
  let T := Finset.univ.filter (fun i ↦ Δ i ≤ τ)
  have hf (i : ι) := exterior_smoothed_weight_bounds hη (hs i) ht
  have hb : 0 ≤ b := zero_le_one.trans G.one_le
  have hscalar := edgeTruncationSum_le Finset.univ Δ f hn
    (A := C*((2*b)*Real.sqrt (2*b))) (by positivity) hE hη hητ
    (fun i _ ↦ (hf i).2.trans (one_div_le_one_div_of_le hη (by linarith)))
    (fun i _ hi ↦ exterior_smoothed_weight_le_inv_gap (η := η) (sub_pos.mp hi) ht)
    (fun R hlo hhi ↦ G.gap_count_le n d hη hC hs hse hcount hlo (by linarith))
  have hnorm := norm_weighted_modes_le T V f (fun i _ ↦ (hV i).1)
    (fun i _ ↦ (hV i).2) (fun i _ ↦ (hf i).1)
  calc
    ‖smoothedEdgeTail n d V s τ η t‖ = ‖∑ i ∈ T, f i • V i‖ / n := by
      rw [smoothedEdgeTail, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        div_eq_inv_mul]
    _ ≤ (∑ i ∈ T, f i)/n := div_le_div_of_nonneg_right hnorm (Nat.cast_nonneg n)
    _ ≤ _ := hscalar

/-- The supremum in equation (sm-tail) for an arbitrary ordered ridge eigenbasis.
The set of norms is bounded above, including when the leading eigenspace is tied. -/
theorem OrderedPencilBasis.smoothedEdgeTail_sup_le {p q n : ℕ}
    (S : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) (hS : S.PosSemidef)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (F : OrderedPencilBasis (ridgeCrossMatrix S) (ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y))
    (dim : 0 < Fintype.card (Fin p ⊕ Fin q)) (hn : 0 < n)
    {η τ R₀ b C E : ℝ} (hη : 0 < η) (hητ : η ≤ τ) (hτ : τ < R₀/8)
    (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hc : HasLocalEdgeCount n F.root (F.root ⟨0,dim⟩) η R₀ b C E) :
    let s := F.root ⟨0,dim⟩
    let values := smoothedEdgeTailNorms n F.root (fun i ↦ edgeModeWeight S (F.basis i)) s τ η
    BddAbove values ∧
      sSup values ≤ 8*(C*((2*b)*Real.sqrt (2*b)))*Real.sqrt τ + 3*E/(n*η) := by
  intro s values
  have hu : 8*(C*((2*b)*Real.sqrt (2*b)))*Real.sqrt τ + 3*E/(n*η) ∈ upperBounds values := by
    rintro _ ⟨t,ht,rfl⟩
    exact smoothedEdgeTail_norm_le_of_localCount hn F.root _ hη hητ hτ hC hE
      (fun i ↦ F.decreasing (show (⟨0,dim⟩ : Fin _) ≤ i from Nat.zero_le _))
      (ordered_edgeModeWeight_bounds hS hx hy F) hc ht
  have hne : values.Nonempty := ⟨_, s, le_rfl, rfl⟩
  exact ⟨⟨_,hu⟩, csSup_le hne hu⟩

end Papers.arxiv_2612_50207
