/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.AlgebraPatchGrowth

public section

/-! One actual common tile with the origin in its interior gives exact
agreement on windows whose radii grow under inflation. -/

noncomputable section

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

theorem shared_parent_gives_expanding_agreement (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hβ : 0 < β) (hσ : Nonerasing σ) (hlen : IsPerronLength σ β ℓ)
    (z w : Suspension σ ℓ) {a : ℝ} {i : Letter}
    (hz : nativeTileAt σ ℓ z a i) (hw : nativeTileAt σ ℓ w a i)
    (ha : a < 0) (he : 0 < a + ℓ i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, agreeOnStarts σ ℓ
      ((nativeInflation σ β ℓ hσ hlen)^[n] z) ((nativeInflation σ β ℓ hσ hlen)^[n] w) (β^n*δ) := by
  let δ := min (-a) (a+ℓ i)/2
  have hδ : 0 < δ := half_pos (lt_min (neg_pos.mpr ha) he)
  have hlo : a ≤ -δ := by dsimp [δ]; linarith [min_le_left (-a) (a+ℓ i)]
  have hhi : δ < a+ℓ i := by dsimp [δ]; linarith [min_le_right (-a) (a+ℓ i)]
  refine ⟨δ,hδ,fun n j b hb ↦ ?_⟩
  have hpow : 0 < β^n := pow_pos hβ n
  obtain ⟨h₁,h₂⟩ := abs_le.mp hb
  have hin : b ∈ Set.Ico (β^n*a) (β^n*(a+ℓ i)) := by
    constructor
    · have hs := mul_le_mul_of_nonneg_left hlo hpow.le
      rw [mul_neg] at hs
      exact hs.trans h₁
    · exact h₂.trans_lt (mul_lt_mul_of_pos_left hhi hpow)
  exact (aligned_parent_descendants σ β ℓ hσ hlen z hz n b j hin).trans
    (aligned_parent_descendants σ β ℓ hσ hlen w hw n b j hin).symm

end Papers.pisot.Pisot.Native
