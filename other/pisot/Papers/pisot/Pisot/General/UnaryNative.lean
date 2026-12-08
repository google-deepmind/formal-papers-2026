/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.Target

import Papers.pisot.Pisot.General.UnaryGeometry
import Papers.pisot.Pisot.General.UnaryWords
import Papers.pisot.Pisot.General.UnarySuspension

public section

namespace Papers.pisot.Pisot.Native
variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

/-- The one-letter case includes the literal legal subshift and the real
Perron suspension with every allowed positive choice of tile length. -/
theorem native_unary_pisot (hcard : AlphabetSize.card = 1) (σ : Substitution) (β : ℝ)
    (_hp : IsPrimitive σ) (hP : IsIrreduciblePisot σ β) :
    SymbolicPurePoint σ ∧ (∃ ℓ, IsPerronLength σ β ℓ) ∧
      ∀ ℓ, IsPerronLength σ β ℓ → TilingPurePoint σ ℓ := by
  let _ : Subsingleton Letter := by
    unfold Letter
    rw [hcard]
    infer_instance
  have hg : 2 ≤ (σ 0).length := by
    have hb := hP.2.1
    rw [unary_expansion_eq_length σ β hP] at hb
    exact_mod_cast hb
  obtain ⟨o⟩ := unary_legal_row σ hg
  let _ : Subsingleton (Subshift σ) := ⟨fun x y => Subtype.ext (funext fun _ =>
      Subsingleton.elim _ _)⟩
  exact ⟨unary_shift_spectrum o, ⟨_, unary_length_one_is_perron σ β hP⟩,
    fun ℓ hl => unary_tiling_spectrum o ℓ hl.1⟩

end Papers.pisot.Pisot.Native
