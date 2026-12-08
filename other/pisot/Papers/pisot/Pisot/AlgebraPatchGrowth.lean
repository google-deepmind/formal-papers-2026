/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.AlgebraPacketFrequencies
public import Papers.pisot.Pisot.ExpansionDescendants

public section

/-! Agreement of absolute native tile patches propagates to growing exact
windows under the actual word-substitution map on the suspension. -/

noncomputable section

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

open Papers.pisot.Pisot.Geometry Set

theorem native_tile_covers (σ : Substitution) (ℓ : Letter → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (z : Suspension σ ℓ) (t : ℝ) :
    ∃ a i, nativeTileAt σ ℓ z a i ∧ a ≤ t ∧ t < a + ℓ i := by
  induction z using Quot.ind with
  | _ p =>
    let k := firstNativeStart σ ℓ hℓ p t
    let v := nativeVertex σ ℓ p
    have hk : t ≤ v k := (firstNativeStart_le_iff σ ℓ hℓ p t k).mp le_rfl
    have hs (j : ℤ) : nativeTileAt σ ℓ (Quot.mk (roofRelation σ ℓ) p) (v j)
        (nativeVertexLabel σ ℓ p j) := (nativeTileAt_iff_integer_return σ ℓ p _ _).mpr ⟨j,rfl,rfl⟩
    rcases hk.eq_or_lt with h|h
    · refine ⟨v k,_,hs k,h.ge,?_⟩
      linarith [hℓ (nativeVertexLabel σ ℓ p k)]
    · have hpre : v (k-1) < t := by
        rw [← not_le, show v (k-1) = nativeVertex σ ℓ p (k-1) from rfl, ← firstNativeStart_le_iff]
        change ¬ k ≤ k-1
        omega
      refine ⟨v (k-1),_,hs _,hpre.le,?_⟩
      have he := nativeVertex_succ σ ℓ p (k-1)
      simp only [sub_add_cancel] at he
      change t < nativeVertex σ ℓ p (k-1) + ℓ (nativeVertexLabel σ ℓ p (k-1))
      rw [← he]
      exact h

theorem aligned_parent_descendants (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hσ : Nonerasing σ) (hlen : IsPerronLength σ β ℓ) (z : Suspension σ ℓ)
    {a : ℝ} {i : Letter} (hi : nativeTileAt σ ℓ z a i) (n : ℕ) (b : ℝ) (j : Letter)
    (hb : b ∈ Ico (β ^ n * a) (β ^ n * (a + ℓ i))) :
    nativeTileAt σ ℓ ((nativeInflation σ β ℓ hσ hlen)^[n] z) b j ↔
    ∃ p q : Word, iterWord σ n [i] = p ++ j :: q ∧ b = β^n*a + physicalHeight ℓ (population p) := by
  obtain ⟨⟨x,s⟩,hz,ha,hl⟩ := hi
  change -s=a at ha
  change x.val 0=i at hl
  let z₀ := Quot.mk (roofRelation σ ℓ) (x,s)
  have hstart : nativeVertex σ ℓ (x,s) 0 = a := by simpa [nativeVertex] using ha
  have hnext : nativeVertex σ ℓ (x,s) (0+(1:ℕ)) = a+ℓ i := by
    rw [Nat.cast_one, nativeVertex_succ, hstart, nativeVertexLabel_eq_symbol, hl]
  have hw : block x.val 0 1 = [i] := by simp [block,hl]
  have hdesc := nativeInflation_block_tiles_iff σ β ℓ hσ hlen x s 0 1 n j b
  rw [hstart,hnext,hw,hz] at hdesc
  exact (nativeTileAt_iff_hasNativeTile σ ℓ _ _ _).trans ((and_iff_left hb).symm.trans hdesc)

/-- One maximum parent length of margin suffices at every inflation level.
Scaled child starts at either boundary are covered by a unique half-open
parent support, so exact seam positions are included. -/
theorem inflate_agreeOnStarts (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hβ : 0 < β) (hσ : Nonerasing σ) (hlen : IsPerronLength σ β ℓ)
    (H : ℝ) (hH : ∀ i, ℓ i ≤ H) (R : ℝ) (n : ℕ) (z w : Suspension σ ℓ)
    (hag : agreeOnStarts σ ℓ z w (R + H)) :
    agreeOnStarts σ ℓ ((nativeInflation σ β ℓ hσ hlen)^[n] z)
      ((nativeInflation σ β ℓ hσ hlen)^[n] w) (β^n*R) := by
  intro j b hb
  let c := β^n
  have hc : 0 < c := pow_pos hβ _
  let t := b/c
  have ht : |t| ≤ R := by
    change |b/c| ≤ R
    rw [abs_div,abs_of_pos hc,div_le_iff₀ hc]
    simpa only [mul_comm] using hb
  obtain ⟨a,i,hi,ha,ha'⟩ := native_tile_covers σ ℓ hlen.1 z t
  have hH0 := (hlen.1 i).le.trans (hH i)
  have hwa : |a| ≤ R+H := by
    obtain ⟨ht₁,ht₂⟩ := abs_le.mp ht
    exact abs_le.mpr ⟨by linarith [hH i],by linarith⟩
  have hi' := (hag i a hwa).mp hi
  have hct : c*t=b := mul_div_cancel₀ _ hc.ne'
  have hwin : b ∈ Ico (β^n*a) (β^n*(a+ℓ i)) := by
    change c*a ≤ b ∧ b < c*(a+ℓ i)
    rw [← hct]
    exact ⟨mul_le_mul_of_nonneg_left ha hc.le,mul_lt_mul_of_pos_left ha' hc⟩
  exact (aligned_parent_descendants σ β ℓ hσ hlen z hi n b j hwin).trans
    (aligned_parent_descendants σ β ℓ hσ hlen w hi' n b j hwin).symm

end Papers.pisot.Pisot.Native
