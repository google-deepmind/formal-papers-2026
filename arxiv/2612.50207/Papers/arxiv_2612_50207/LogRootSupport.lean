/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.MeasurableRidgeBasis
public import Papers.arxiv_2612_50207.LeadingRootTrial
import Mathlib.Tactic

/-! # Supporting slopes of the log leading ridge root -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix WithLp

variable {p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "N" => Fintype.card I
local notation "lead" dim => Fin.castLE dim (0 : Fin 2)
local notation "B[" S "," x "," y "]" => ridgeMatrix (Matrix.toBlocks₁₁ S) (Matrix.toBlocks₂₂ S) x y

/-- A normalized leading eigenvector gives an affine lower bound for the log root at
every positive penalty pair. The same inequality holds for each vector at a tie. -/
theorem log_leadingRidgeRoot_support (S : Matrix I I ℝ) (hS : S.PosSemidef) (dim : 2 ≤ N)
    {x y x' y' : ℝ} (hx' : 0 < x') (hy' : 0 < y') {w : I → ℝ}
    (hs : 0 < selectedRidgeRoot x y (lead dim) S)
    (hn : w ⬝ᵥ (B[S,x,y] *ᵥ w) = 1)
    (he : ridgeCrossMatrix S *ᵥ w = selectedRidgeRoot x y (lead dim) S • (B[S,x,y] *ᵥ w)) :
    0 < selectedRidgeRoot x' y' (lead dim) S ∧
      Real.log (selectedRidgeRoot x y (lead dim) S) - (x'-x) * ‖toLp 2 (w ∘ Sum.inl)‖^2
        - (y'-y) * ‖toLp 2 (w ∘ Sum.inr)‖^2 ≤ Real.log (selectedRidgeRoot x' y' (lead dim) S) := by
  let s := selectedRidgeRoot x y (lead dim) S
  let t := selectedRidgeRoot x' y' (lead dim) S
  let D := w ⬝ᵥ (B[S,x',y'] *ᵥ w)
  obtain ⟨F, hF, _⟩ := selectedRidgeBasis_spec S hS hx' hy'
  have hw : w ≠ 0 := by
    rintro rfl
    simp at hn
  have hD : 0 < D := by simpa only [D, star_trivial] using F.metric_pos.dotProduct_mulVec_pos hw
  have hnum : w ⬝ᵥ (ridgeCrossMatrix S *ᵥ w) = s := by
    rw [he, dotProduct_smul, hn, smul_eq_mul, mul_one]
  have htrial : s / D ≤ t := by
    apply (div_le_iff₀ hD).2
    simpa only [hnum, hF, D, t] using form_le_top F dim w
  have hD' : D = 1 + (x'-x) * ‖toLp 2 (w ∘ Sum.inl)‖^2
      + (y'-y) * ‖toLp 2 (w ∘ Sum.inr)‖^2 := by
    rw [← hn]
    simp [D, ridgeMatrix, fromBlocks_mulVec, dotProduct_block, add_mulVec, dotProduct_add,
      smul_mulVec, dotProduct_smul, dot_self_eq_normSq]
    ring
  refine ⟨(div_pos hs hD).trans_le htrial, ?_⟩
  have hlog := Real.log_le_log (div_pos hs hD) htrial
  rw [Real.log_div hs.ne' hD.ne'] at hlog
  have htan := Real.log_le_sub_one_of_pos hD
  change Real.log s - _ - _ ≤ Real.log t
  linarith only [hlog, htan, hD']

/-- The supporting inequality for the direction returned by the sample ridge CCA fit. -/
theorem log_selectedLeadingRoot_support (S : Matrix I I ℝ) (hS : S.PosSemidef) (dim : 2 ≤ N)
    {x y x' y' : ℝ} (hx : 0 < x) (hy : 0 < y) (hx' : 0 < x') (hy' : 0 < y')
    (hs : 0 < selectedRidgeRoot x y (lead dim) S) :
    let w := selectedRidgeDirection x y (lead dim) S
    0 < selectedRidgeRoot x' y' (lead dim) S ∧
      Real.log (selectedRidgeRoot x y (lead dim) S) - (x'-x) * ‖toLp 2 (w ∘ Sum.inl)‖^2
        - (y'-y) * ‖toLp 2 (w ∘ Sum.inr)‖^2 ≤ Real.log (selectedRidgeRoot x' y' (lead dim) S) := by
  obtain ⟨F, hF, hw⟩ := selectedRidgeBasis_spec S hS hx hy
  apply log_leadingRidgeRoot_support S hS dim hx' hy' hs
  · simpa only [hw, eq_self, ite_true] using F.orth (lead dim) (lead dim)
  · simpa only [hF, hw] using F.eigen (lead dim)

end Papers.arxiv_2612_50207
