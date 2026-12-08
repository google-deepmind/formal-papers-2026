/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.AlgebraNativeStarts
public import Papers.pisot.Pisot.GeometryNativeStarts

public section

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

/-- Counting the native vertices as a set or summing one atom over every
integer return gives the same finite signed counting function. -/
theorem nativeWindowAtoms_eq_return_sum (σ : Substitution) (ℓ : Letter → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) (W : ℝ) (z : Suspension σ ℓ) (i : Letter) :
    nativeWindowAtoms σ ℓ hℓ W z i = Geometry.nativeWindowAtoms σ ℓ W z i := by
  classical
  induction z using Quot.ind with
  | _ p =>
    ext s
    rw [nativeWindowAtoms_apply σ ℓ hℓ W (Quot.mk (roofRelation σ ℓ) p) i s]
    by_cases h : |s| ≤ W ∧ nativeTileAt σ ℓ (Quot.mk (roofRelation σ ℓ) p) s i
    · rw [ite_eq_left h]
      obtain ⟨k, hk, hc⟩ := (nativeTileAt_iff_integer_return σ ℓ p s i).mp h.2
      change Geometry.nativeVertex σ ℓ p k = s at hk
      change Geometry.nativeVertexLabel σ ℓ p k = i at hc
      have he := Geometry.nativeWindowAtoms_at_vertex σ ℓ hℓ (R := W) p k (by simpa only
          [hk] using h.1)
      rwa [hk, hc, eq_comm] at he
    · rw [ite_eq_right h, eq_comm]
      by_contra he
      obtain ⟨hs, k, hk, hc⟩ :=
        (Geometry.nativeWindowAtoms_ne_zero_iff σ ℓ hℓ W p i s).mp he
      exact h ⟨hs, (nativeTileAt_iff_integer_return σ ℓ p s i).mpr ⟨k, hk, hc⟩⟩

end Papers.pisot.Pisot.Native
