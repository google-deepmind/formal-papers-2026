/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.Forcing.FiniteLift
public import Papers.HeineShephard.Forcing.Nonpolytopal
public import Papers.HeineShephard.Reduction.Dimensions

/-!
# The extension of Proposition 6.3 in all larger dimensions

Multiplying by the power of i preserves the obstruction at c. Extra
variables may then be discarded by setting their weights to zero.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Arithmetic.Forcing

open VolumePolynomials VolumePolynomials.BodySupport Shear PolytopeGeometry
open scoped Pointwise

theorem five_squarefree : SquarefreeAt 3 (realArray fiveCubic) := by
  have he : realArray fiveCubic = cubic five (realTable fiveTable) := five_cast
  rw [he]
  have h (j : Option Mark) : realTable fiveTable (some .I) (some .I) j = 0 := by
    rcases j with _ | j
    · norm_num [realTable, fiveTable, extra]
    rw [table_marks, Diagram.repeated_I]
  exact cubic_squarefree (u := five) five_table_symmetric h

theorem extended (m k : ℕ) :
    let c := realArray (pad m (shifted 3 k fiveCubic))
    c ∈ VolumeLocus (5 + m) (3 + k) ∧
      ∀ X, Realizes X c → ¬IsFiniteHull (X (Fin.castAdd m 1) : Set (Space (3 + k))) := by
  dsimp only
  rw [pad_cast, shifted_cast]
  refine ⟨(Arithmetic.section_iff m k (by norm_num) _ five_squarefree).mpr rational_cubic.1,
    ?_⟩
  intro X hx hp
  rw [pad_real] at hx
  obtain ⟨Y, hy, hf⟩ := finite_shift (d := 2) five_squarefree hx.discard_extra
  exact five_obstruction hy (hf 1 (by decide) hp)

theorem no_polytopes {n d : ℕ} (hn : 5 ≤ n) (hd : 3 ≤ d) :
    ∃ c : MultiIndex n d → ℚ, realArray c ∈ VolumeLocus n d ∧
      ∀ X, Realizes X (realArray c) → ¬∀ i, IsFiniteHull (X i : Set (Space d)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  exact ⟨_, (extended m k).1, fun X hx hp => (extended m k).2 X hx (hp _)⟩

end Papers.HeineShephard.Arithmetic.Forcing
