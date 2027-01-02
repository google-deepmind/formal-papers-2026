/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.NoiseTraceSecant
public import Papers.arxiv_2612_50207.RidgeRootMonotonicity
import Mathlib.Tactic

/-! # Dependence of the largest noise root on the penalties -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix

variable {p q r : ℕ}
local notation "I" => Fin p ⊕ Fin q

/-- Increasing either positive penalty decreases the largest noise root weakly.
Positive penalties suffice even when the marginal Gram matrices are singular. -/
theorem largestNoiseRoot_antitone_penalties (n : ℕ) (W : Matrix (Fin r) I ℝ)
    {x y x' y' : ℝ} (hx : 0 < x) (hy : 0 < y) (hxx : x ≤ x') (hyy : y ≤ y') :
    largestNoiseRoot n W x' y' ≤ largestNoiseRoot n W x y := by
  classical
  by_cases hdim : (Finset.univ : Finset (Fin (Fintype.card I))).Nonempty
  · obtain ⟨j, _⟩ := hdim
    have hcard : 0 < Fintype.card I := Nat.zero_lt_of_lt j.isLt
    let k : Fin (Fintype.card I) := ⟨0, hcard⟩
    have hk : k.val < max p q := by
      simp only [Fintype.card_sum, Fintype.card_fin] at hcard
      change 0 < max p q
      omega
    let S := bulkGram n W
    let B := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y
    let D := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x' y'
    have hS : S.PosSemidef := by
      simpa only [S, bulkGram, conjTranspose_eq_transpose_of_trivial] using
        (posSemidef_conjTranspose_mul_self W).smul
          (inv_nonneg.mpr (Nat.cast_nonneg n) : 0 ≤ (n : ℝ)⁻¹)
    obtain ⟨F, hF, _⟩ := selectedRidgeBasis_spec S hS hx hy
    obtain ⟨G, hG, _⟩ := selectedRidgeBasis_spec S hS (hx.trans_le hxx) (hy.trans_le hyy)
    -- On a leading trial subspace the numerator is nonnegative, while the penalty
    -- increase enlarges the denominator of the generalized Rayleigh quotient.
    obtain ⟨v, hv, hn, hu⟩ := (F.courantFischer k).2 _ (G.leading_finrank k).ge
    have hl := (G.courantFischer k).1 v hv hn
    have hp : 0 < v ⬝ᵥ (B *ᵥ v) := by
      simpa only [star_trivial] using F.metric_pos.dotProduct_mulVec_pos hn
    have hd : 0 < v ⬝ᵥ (D *ᵥ v) := by
      simpa only [star_trivial] using G.metric_pos.dotProduct_mulVec_pos hn
    have hb : v ⬝ᵥ (B *ᵥ v) ≤ v ⬝ᵥ (D *ᵥ v) := by
      simp [B, D, ridgeMatrix, fromBlocks_mulVec, dotProduct_block, add_mulVec, dotProduct_add,
        smul_mulVec, dotProduct_smul, dot_self_eq_normSq]
      gcongr
    change G.root k ≤ (v ⬝ᵥ (ridgeCrossMatrix S *ᵥ v)) / (v ⬝ᵥ (D *ᵥ v)) at hl
    have hc := (mul_nonneg (G.ridgeRoot_nonneg_of_lt_max k hk) hd.le).trans
      ((le_div_iff₀ hd).mp hl)
    have htop : G.root k ≤ F.root k :=
      hl.trans ((div_le_div_of_nonneg_left hc hp hb).trans hu)
    rw [largestNoiseRoot, dite_eq_left ⟨j, Finset.mem_univ j⟩]
    apply Finset.sup'_le
    intro i _
    calc
      selectedRidgeRoot x' y' i S = G.root i := (hG i).symm
      _ ≤ G.root k := G.decreasing (show k ≤ i from Nat.zero_le _)
      _ ≤ F.root k := htop
      _ = selectedRidgeRoot x y k S := hF k
      _ ≤ largestNoiseRoot n W x y := selectedRidgeRoot_le_largestNoiseRoot n W x y k
  · simp only [largestNoiseRoot, dite_eq_right hdim, le_refl]

end Papers.arxiv_2612_50207.SphericalDesign
