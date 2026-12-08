/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.NativeCrossingCuts

public section

/-! # Genuine native segments chosen by two physical cuts -/

noncomputable section
namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

open Set Papers.pisot.Pisot.Geometry

/-- Natural difference between the indices of the first starts at the two cuts. -/
def cutLength (σ : Substitution) (ℓ : Letter → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (row : CoverRow σ) (a b : ℝ) : ℕ :=
  (firstNativeStart σ ℓ hℓ row b - firstNativeStart σ ℓ hℓ row a).toNat

theorem first_add_cutLength (σ : Substitution) (ℓ : Letter → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (row : CoverRow σ) {a b : ℝ} (hab : a ≤ b) :
    firstNativeStart σ ℓ hℓ row a + (cutLength σ ℓ hℓ row a b : ℤ) = firstNativeStart σ ℓ hℓ
        row b := by
  have h := firstNativeStart_mono σ ℓ hℓ row hab
  unfold cutLength
  omega

/-- Register the word between the two cuts at its initial grid coordinate relative to `o`. -/
@[expose] def nativeCutSegment (σ : Substitution) (ℓ : Letter → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (row : CoverRow σ) (o a b : ℝ) : RegisteredSegment :=
  let k := firstNativeStart σ ℓ hℓ row a
  ⟨gridCoordinate ℓ o (nativeVertex σ ℓ row k), block row.1.val k (cutLength σ ℓ hℓ row a b)⟩

/-- Register the segment between the two physical cuts in each packet row. -/
@[expose] def nativeCutSegments {c : ℕ} (σ : Substitution) (ℓ : Letter → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (row : Fin c → CoverRow σ) (o a b : ℝ) : List RegisteredSegment :=
  (packetIndices c).map fun j ↦ nativeCutSegment σ ℓ hℓ (row j) o a b

/-- Every vertex of each packet row belongs to the physical population grid based at `o`. -/
@[expose] def RowsOnGrid {c : ℕ} (σ : Substitution) (ℓ : Letter → ℝ) (row : Fin c → CoverRow σ)
    (o : ℝ) : Prop :=
  ∀ j k, OnPopulationGrid ℓ o (nativeVertex σ ℓ (row j) k)

theorem rowsOnGrid_of_same_phase {σ : Substitution} {β : ℝ} {ℓ : Letter → ℝ}
    (d : NativeTorusLift σ β ℓ) {c : ℕ} (row : Fin c → CoverRow σ) {T : Suspension σ ℓ}
    (hphase : ∀ j, d.phase T = d.phase (representedRows σ ℓ row j))
    {o : ℝ} {i : Letter} (ho : nativeTileAt σ ℓ T o i) : RowsOnGrid σ ℓ row o := by
  intro j k
  exact onPopulationGrid_of_same_phase d (hphase j) ho
    ((nativeTileAt_iff_integer_return σ ℓ (row j) _ _).mpr ⟨k, rfl, rfl⟩)

theorem nativeCutSegment_finish (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hP : IsIrreduciblePisot σ β) (hlen : IsPerronLength σ β ℓ) (row : CoverRow σ) (o a b : ℝ)
    (hab : a ≤ b) (hgrid : ∀ k, OnPopulationGrid ℓ o (nativeVertex σ ℓ row k)) :
    (nativeCutSegment σ ℓ hlen.1 row o a b).finish =
      gridCoordinate ℓ o (parentRight ℓ (crossingParent σ ℓ hlen.1 row b)) := by
  rw [crossingParent_right]
  let k := firstNativeStart σ ℓ hlen.1 row a
  let l := firstNativeStart σ ℓ hlen.1 row b
  let m := cutLength σ ℓ hlen.1 row a b
  apply physicalHeight_injective σ β ℓ hP hlen
  change physicalHeight ℓ (gridCoordinate ℓ o (nativeVertex σ ℓ row k) + population
      (block row.1.val k m)) = _
  rw [map_add]
  have hend := nativeVertex_block_length σ ℓ row k m
  rw [show k+(m:ℤ)=l from first_add_cutLength σ ℓ hlen.1 row hab] at hend
  linarith [gridCoordinate_spec (hgrid k), gridCoordinate_spec (hgrid l)]

/-- The two first-vertex lists and two last-vertex lists agree as population
multisets. The permutations come separately from the left and right cuts. -/
theorem nativeCutSegments_boundaries {c : ℕ} (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hP : IsIrreduciblePisot σ β) (hlen : IsPerronLength σ β ℓ)
    (P Q : Fin c → CoverRow σ) (o a b : ℝ) (hab : a ≤ b)
    (hgridP : RowsOnGrid σ ℓ P o) (hgridQ : RowsOnGrid σ ℓ Q o)
    (ha : CrossingMultiplicitiesEqual σ ℓ (representedRows σ ℓ P) (representedRows σ ℓ Q) a)
    (hb : CrossingMultiplicitiesEqual σ ℓ (representedRows σ ℓ P) (representedRows σ ℓ Q) b) :
    let U := nativeCutSegments σ ℓ hlen.1 P o a b
    let V := nativeCutSegments σ ℓ hlen.1 Q o a b
    (U.map RegisteredSegment.start).Perm (V.map RegisteredSegment.start) ∧
      (U.map RegisteredSegment.finish).Perm (V.map RegisteredSegment.finish) := by
  let g (v : PositionedParent) := gridCoordinate ℓ o (parentRight ℓ v)
  have hA := (crossingParents_perm σ ℓ hlen.1 P Q a ha).map g
  have hB := (crossingParents_perm σ ℓ hlen.1 P Q b hb).map g
  constructor
  · simpa only [nativeCutSegments, List.map_map, Function.comp_def, g, crossingParent_right,
      nativeCutSegment] using hA
  · simp only [nativeCutSegments, List.map_map, Function.comp_def,
      nativeCutSegment_finish σ β ℓ hP hlen _ o a b hab (hgridP _),
      nativeCutSegment_finish σ β ℓ hP hlen _ o a b hab (hgridQ _)]
    simpa only [List.map_map, Function.comp_def, g] using hB

end Papers.pisot.Pisot.Native
