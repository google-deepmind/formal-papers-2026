/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.NoiseRootPenaltyOrder

/-! # Monotonicity of the leading root of a full data pencil -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Matrix

variable {p q n : ℕ}
local notation "I" => Fin p ⊕ Fin q

/-- For any data matrix with at least one column, the first ordered root is the
maximum over the spectrum. Thus bounds for the maximum apply to the full data pencil. -/
private theorem selectedLeadingRoot_eq_max (Z : Matrix (Fin n) I ℝ)
    (hcard : 0 < Fintype.card I) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    selectedRidgeRoot x y ⟨0, hcard⟩ (empiricalGram Z) = largestNoiseRoot n Z x y := by
  classical
  let j : Fin (Fintype.card I) := ⟨0, hcard⟩
  change selectedRidgeRoot x y j (bulkGram n Z) = largestNoiseRoot n Z x y
  apply le_antisymm (selectedRidgeRoot_le_largestNoiseRoot n Z x y j)
  rw [largestNoiseRoot, dite_eq_left ⟨j, Finset.mem_univ j⟩]
  apply Finset.sup'_le
  intro i _
  obtain ⟨F, hr, _⟩ := selectedRidgeBasis_spec (empiricalGram Z) (empiricalGram_posSemidef Z) hx hy
  exact (hr i).symm.le.trans ((F.decreasing (show j ≤ i from Nat.zero_le _)).trans (hr j).le)

/-- Increasing either ridge penalty weakly decreases the leading sample root,
including when the marginal sample covariance matrices are singular. -/
theorem selectedLeadingRoot_antitone_penalties (Z : Matrix (Fin n) I ℝ)
    (hcard : 0 < Fintype.card I) {x y x' y' : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxx : x ≤ x') (hyy : y ≤ y') :
    selectedRidgeRoot x' y' ⟨0, hcard⟩ (empiricalGram Z) ≤
      selectedRidgeRoot x y ⟨0, hcard⟩ (empiricalGram Z) := by
  rw [selectedLeadingRoot_eq_max Z hcard (hx.trans_le hxx) (hy.trans_le hyy),
    selectedLeadingRoot_eq_max Z hcard hx hy]
  exact largestNoiseRoot_antitone_penalties n Z hx hy hxx hyy

end Papers.arxiv_2612_50207.SphericalDesign
