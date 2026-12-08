/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.NativeRegisteredCuts
public import Papers.pisot.Pisot.NativeCutTail

public section

/-! # Exact signed counts after cancelling crossing-parent descendants -/

noncomputable section
namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

open Set Papers.pisot.Pisot.Geometry
open scoped BigOperators

theorem cutBlock_indicator (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ) (hβ : 0 < β)
    (hσ : Nonerasing σ) (hlen : IsPerronLength σ β ℓ) (row : CoverRow σ) {a b : ℝ}
    (hab : a ≤ b) (n : ℕ) (i : Letter) (s : ℝ) :
    indicatorInt (inflatedBlockHasTile σ β ℓ hσ hlen row (firstNativeStart σ ℓ hlen.1 row a)
      (cutLength σ ℓ hlen.1 row a b) n i s) =
    indicatorInt (inflatedRowTile σ β ℓ hσ hlen row n i s ∧ s ∈ Ico (β^n*a) (β^n*b)) -
      indicatorInt (crossingTail σ β ℓ n (crossingParent σ ℓ hlen.1 row a) a i s) +
      indicatorInt (crossingTail σ β ℓ n (crossingParent σ ℓ hlen.1 row b) b i s) := by
  simp only [inflatedBlockHasTile, first_add_cutLength σ ℓ hlen.1 row hab,
    crossingTail_iff σ β ℓ hβ hσ hlen]
  have hfirst (v : ℝ) := (firstNativeStart_le_iff σ ℓ hlen.1 row v _).mp le_rfl
  have hmono := (strictMono_nativeVertex σ ℓ hlen.1 row).monotone (firstNativeStart_mono σ ℓ
      hlen.1 row hab)
  exact interval_indicator_cut _ _ _ _ _ _ (mul_le_mul_of_nonneg_left hab (pow_nonneg hβ.le n))
    (mul_le_mul_of_nonneg_left (hfirst a) (pow_nonneg hβ.le n))
    (mul_le_mul_of_nonneg_left (hfirst b) (pow_nonneg hβ.le n))
    (mul_le_mul_of_nonneg_left hmono (pow_nonneg hβ.le n))

omit [AlphabetSize alphabetCard] in
open Classical in
theorem packetIndices_countP_int {c : ℕ} (p : Fin c → Prop) :
    ((packetIndices c).countP (fun j ↦ decide (p j)) : ℤ) = ∑ j, indicatorInt (p j) := by
  rw [packetIndices_countP]
  simp only [indicatorInt, Finset.sum_boole]

theorem equal_crossingTail_sums {c : ℕ} (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) (P Q : Fin c → CoverRow σ) (a : ℝ)
    (ha : CrossingMultiplicitiesEqual σ ℓ (representedRows σ ℓ P) (representedRows σ ℓ Q) a)
    (n : ℕ) (i : Letter) (s : ℝ) :
    (∑ j, indicatorInt (crossingTail σ β ℓ n (crossingParent σ ℓ hℓ (P j) a) a i s)) =
      ∑ j, indicatorInt (crossingTail σ β ℓ n (crossingParent σ ℓ hℓ (Q j) a) a i s) := by
  let f (q : PositionedParent) := indicatorInt (crossingTail σ β ℓ n q a i s)
  have h := ((crossingParents_perm σ ℓ hℓ P Q a ha).map f).sum_eq
  simpa only [packetIndices, List.map_map, Function.comp_def, Finset.sum_map_toList, f] using h

/-- Every signed coefficient of a genuine neutral cut is exactly the full
inflated-packet multiplicity difference restricted to the common physical
interval. Equal crossing-parent multisets cancel at every inflation level. -/
theorem inflated_cut_count_difference {c : ℕ} (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hprim : IsPrimitive σ) (hP : IsIrreduciblePisot σ β) (hlen : IsPerronLength σ β ℓ)
    (P Q : Fin c → CoverRow σ) (o a b : ℝ) (hab : a ≤ b)
    (hgridP : RowsOnGrid σ ℓ P o) (hgridQ : RowsOnGrid σ ℓ Q o)
    (ha : CrossingMultiplicitiesEqual σ ℓ (representedRows σ ℓ P) (representedRows σ ℓ Q) a)
    (hb : CrossingMultiplicitiesEqual σ ℓ (representedRows σ ℓ P) (representedRows σ ℓ Q) b)
    (n : ℕ) (v : Population) (i : Letter) :
    let s := β^n*o + physicalHeight ℓ v
    let full := fun (R : Fin c → CoverRow σ) ↦ packetNativeProfile σ ℓ
      (fun j ↦ (nativeInflation σ β ℓ hprim.nonerasing hlen)^[n] (representedRows σ ℓ R j)) s i
    let cut := fun (R : Fin c → CoverRow σ) ↦ (packetOccurrences
      (inflateSegments σ n (nativeCutSegments σ ℓ hlen.1 R o a b))).count (v, i)
    (cut P : ℤ) - (cut Q : ℤ) = if s ∈ Ico (β^n*a) (β^n*b) then (full P : ℤ) -
        (full Q : ℤ) else 0 := by
  classical
  dsimp only
  let s := β^n*o + physicalHeight ℓ v
  let G (R : Fin c → CoverRow σ) (t : ℝ) := ∑ j, indicatorInt (crossingTail σ β ℓ n
      (crossingParent σ ℓ hlen.1 (R j) t) t i s)
  let F (R : Fin c → CoverRow σ) := packetNativeProfile σ ℓ
      (fun j ↦ (nativeInflation σ β ℓ hprim.nonerasing hlen)^[n] (representedRows σ ℓ R j)) s i
  have hfull (R : Fin c → CoverRow σ) : (∑ j, indicatorInt (inflatedRowTile σ β ℓ
      hprim.nonerasing hlen (R j) n i s)) = (F R : ℤ) := by
    simp only [F, packetNativeProfile, indicatorInt, Finset.sum_boole]
    congr 1
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (nativeTileAt_iff_hasNativeTile σ ℓ _ s i).symm
  have hrow (R : Fin c → CoverRow σ) (hgrid : RowsOnGrid σ ℓ R o) :
      (((packetOccurrences (inflateSegments σ n (nativeCutSegments σ ℓ hlen.1 R o a b))).count
          (v, i)) : ℤ) =
        (if s ∈ Ico (β^n*a) (β^n*b) then (F R : ℤ) else 0) - G R a + G R b := by
    have hc := inflated_packetOccurrences_count σ β ℓ hprim hP hlen (packetIndices c) R
      (fun j ↦ firstNativeStart σ ℓ hlen.1 (R j) a) (fun j ↦ cutLength σ ℓ hlen.1 (R j) a b)
      (fun j ↦ gridCoordinate ℓ o (nativeVertex σ ℓ (R j) (firstNativeStart σ ℓ hlen.1 (R j) a)))
      o (fun j _ ↦ (gridCoordinate_spec (hgrid j _)).symm) n v i
    change (((packetOccurrences (inflateSegments σ n (nativeBlockSegments _ _ _ _ _))).count
        (v, i)) : ℤ) = _
    rw [hc, packetIndices_countP_int]
    simp_rw [cutBlock_indicator σ β ℓ (lt_trans zero_lt_one hP.2.1) hprim.nonerasing hlen _ hab]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    change (∑ j, indicatorInt (inflatedRowTile σ β ℓ hprim.nonerasing hlen (R j) n i s ∧
        s ∈ Ico (β^n*a) (β^n*b))) - G R a + G R b = _
    by_cases h : s ∈ Ico (β^n*a) (β^n*b)
    · simp only [h, and_true, ite_true, hfull]
    · simp [h, indicatorInt]
  rw [hrow P hgridP, hrow Q hgridQ, show G P a = G Q a from equal_crossingTail_sums σ β ℓ hlen.1
      P Q a ha n i s, show G P b = G Q b from equal_crossingTail_sums σ β ℓ hlen.1 P Q b hb n i s]
  change _ = if s ∈ Ico (β^n*a) (β^n*b) then (F P : ℤ) - (F Q : ℤ) else 0
  split_ifs <;> ring

end Papers.pisot.Pisot.Native
