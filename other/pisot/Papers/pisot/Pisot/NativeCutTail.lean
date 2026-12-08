/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.NativeCrossingCuts

public section

/-! # Cancellation of the descendants of the two crossing parents -/

noncomputable section
namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

open Set Papers.pisot.Pisot.Geometry
open scoped BigOperators

/-- A true child of the specified positioned parent whose start lies in the
piece between a physical cut and the next whole-parent boundary. -/
def crossingTail (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ) (n : ℕ)
    (q : PositionedParent) (a : ℝ) (i : Letter) (s : ℝ) : Prop :=
  s ∈ Ico (β^n*a) (β^n*parentRight ℓ q) ∧ ∃ u v : Word,
    iterWord σ n [q.2] = u ++ i :: v ∧ s = β^n*q.1 + physicalHeight ℓ (population u)

/-- A tile of label `i` starts at `s` in the row after `n` inflations. -/
@[expose] def inflatedRowTile (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hσ : Nonerasing σ) (hlen : IsPerronLength σ β ℓ) (row : CoverRow σ)
    (n : ℕ) (i : Letter) (s : ℝ) : Prop :=
  HasNativeTile σ ℓ ((nativeInflation σ β ℓ hσ hlen)^[n] (Quot.mk (roofRelation σ ℓ) row)) i s

theorem crossingTail_iff (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ) (hβ : 0 < β)
    (hσ : Nonerasing σ) (hlen : IsPerronLength σ β ℓ) (row : CoverRow σ)
    (a : ℝ) (n : ℕ) (i : Letter) (s : ℝ) :
    crossingTail σ β ℓ n (crossingParent σ ℓ hlen.1 row a) a i s ↔
      inflatedRowTile σ β ℓ hσ hlen row n i s ∧
        s ∈ Ico (β^n*a) (β^n * nativeVertex σ ℓ row (firstNativeStart σ ℓ hlen.1 row a)) := by
  let k := firstNativeStart σ ℓ hlen.1 row a
  let j := k-1
  have hj : j+1=k := by dsimp [j]; omega
  have hjlt : nativeVertex σ ℓ row j < a := by
    apply lt_of_not_ge
    intro h
    have hj' := (firstNativeStart_le_iff σ ℓ hlen.1 row a j).mpr h
    change k ≤ k-1 at hj'
    omega
  have hsingle : block row.1.val j 1 = [row.1.val j] := by simp [block]
  have hh := nativeInflation_block_tiles_iff σ β ℓ hσ hlen row.1 row.2 j 1 n i s
  rw [Nat.cast_one, hj, hsingle] at hh
  unfold crossingTail
  rw [crossingParent_right]
  constructor
  · rintro ⟨hin, hword⟩
    exact ⟨(hh.mpr hword).1, hin⟩
  · rintro ⟨ht, hin⟩
    exact ⟨hin, hh.mp ⟨ht, (mul_le_mul_of_nonneg_left hjlt.le (pow_nonneg hβ.le n)).trans
        hin.1, hin.2⟩⟩

open Classical in
/-- Additive indicator of a proposition, with signed integers for physical
boundary cancellation. -/
@[expose] def indicatorInt (p : Prop) : ℤ := if p then 1 else 0

omit [AlphabetSize alphabetCard] in
theorem interval_indicator_cut (t : Prop) (a b A B s : ℝ)
    (hab : a ≤ b) (haA : a ≤ A) (hbB : b ≤ B) (hAB : A ≤ B) :
    indicatorInt (t ∧ s ∈ Ico A B) = indicatorInt (t ∧ s ∈ Ico a b) -
      indicatorInt (t ∧ s ∈ Ico a A) + indicatorInt (t ∧ s ∈ Ico b B) := by
  classical
  unfold indicatorInt
  simp only [mem_Ico]
  split_ifs <;> grind

end Papers.pisot.Pisot.Native
