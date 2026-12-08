/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.ExpansionCoefficients
public import Papers.pisot.Pisot.NativeCuts

public section

/-! # Inflated native packet cuts

A parent block is registered by its genuine word and its population start
on a common physical grid. Lists retain row multiplicity. Their signed
Laurent coefficients count the actual tiles of the inflated rows inside
their respective half-open cuts.
-/

noncomputable section

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

open Papers.pisot.Pisot.Geometry Set

/-- Test the given labeled start in the actual inflated row and inside
the scaled endpoints of its specified finite parent block. -/
@[expose] def inflatedBlockHasTile (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hσ : Nonerasing σ) (hlen : IsPerronLength σ β ℓ) (row : Subshift σ × ℝ)
    (k : ℤ) (m n : ℕ) (i : Letter) (b : ℝ) : Prop :=
  HasNativeTile σ ℓ ((nativeInflation σ β ℓ hσ hlen)^[n] (Quot.mk (roofRelation σ ℓ) row)) i b ∧
    b ∈ Ico (β^n * nativeVertex σ ℓ row k) (β^n * nativeVertex σ ℓ row (k+m))

theorem inflatedBlockHasTile_iff_windowAtoms (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hσ : Nonerasing σ) (hlen : IsPerronLength σ β ℓ) (row : Subshift σ × ℝ)
    (k : ℤ) (m n : ℕ) (i : Letter) (b R : ℝ) (hb : |b| ≤ R) :
    inflatedBlockHasTile σ β ℓ hσ hlen row k m n i b ↔
      Geometry.nativeWindowAtoms σ ℓ R
        ((nativeInflation σ β ℓ hσ hlen)^[n] (Quot.mk (roofRelation σ ℓ) row)) i b ≠ 0 ∧
      b ∈ Ico (β^n * nativeVertex σ ℓ row k) (β^n * nativeVertex σ ℓ row (k+m)) := by
  simp only [inflatedBlockHasTile, nativeWindowAtoms_ne_zero_iff_hasNativeTile σ ℓ hlen.1,
    hb, true_and]

open Classical in
private theorem count_inflated_word (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hprim : IsPrimitive σ) (hP : IsIrreduciblePisot σ β) (hlen : IsPerronLength σ β ℓ)
    (row : Subshift σ × ℝ) (k : ℤ) (m n : ℕ) (u v : Population) (i : Letter) (o : ℝ)
    (hreg : nativeVertex σ ℓ row k = o + physicalHeight ℓ u) :
    (occurrences ((pushPopulation σ)^[n] u) (iterWord σ n (block row.1.val k m))).count (v, i) =
      if inflatedBlockHasTile σ β ℓ hprim.nonerasing hlen row k m n i
        (β^n*o + physicalHeight ℓ v) then 1 else 0 := by
  obtain ⟨x, t⟩ := row
  have hh := iterate_wordChain_coeff_nativeTile σ β ℓ hprim hP hlen x t k m n u v i
  dsimp only at hh
  rw [iterate_wordChain_coeff] at hh
  have hb : β^n * (nativeVertex σ ℓ (x, t) k - physicalHeight ℓ u) + physicalHeight ℓ v =
      β^n*o + physicalHeight ℓ v := by rw [hreg]; ring
  rw [hb] at hh
  unfold inflatedBlockHasTile
  split_ifs at hh ⊢ <;> exact_mod_cast hh

/-- Register the actual finite parent blocks on the common population grid. -/
@[expose]
def nativeBlockSegments {ι : Type*} {σ : Substitution} (J : List ι) (row : ι → Subshift σ × ℝ)
    (k : ι → ℤ) (m : ι → ℕ) (u : ι → Population) : List RegisteredSegment :=
  J.map fun j => ⟨u j, block (row j).1.val (k j) (m j)⟩

open Classical in
/-- Literal occurrence counts, including repeated rows in the packet. The
common physical test position is determined by the chosen grid origin. -/
theorem inflated_packetOccurrences_count {ι : Type*} (σ : Substitution) (β : ℝ)
    (ℓ : Letter → ℝ) (hprim : IsPrimitive σ) (hP : IsIrreduciblePisot σ β)
    (hlen : IsPerronLength σ β ℓ) (J : List ι) (row : ι → Subshift σ × ℝ)
    (k : ι → ℤ) (m : ι → ℕ) (u : ι → Population) (o : ℝ)
    (hreg : ∀ j ∈ J, nativeVertex σ ℓ (row j) (k j) = o + physicalHeight ℓ (u j))
    (n : ℕ) (v : Population) (i : Letter) :
    (packetOccurrences (inflateSegments σ n (nativeBlockSegments J row k m u))).count (v, i) =
      J.countP (fun j => decide (inflatedBlockHasTile σ β ℓ hprim.nonerasing hlen
        (row j) (k j) (m j) n i (β^n*o + physicalHeight ℓ v))) := by
  induction J with
  | nil => rfl
  | cons j J ih =>
    have hs : packetOccurrences (inflateSegments σ n (nativeBlockSegments (j::J) row k m u)) =
        occurrences ((pushPopulation σ)^[n] (u j)) (iterWord σ n (block (row j).1.val (k j)
            (m j))) ++
        packetOccurrences (inflateSegments σ n (nativeBlockSegments J row k m u)) := rfl
    rw [hs, List.count_append, ih (fun a ha => hreg a (List.mem_cons_of_mem _ ha)),
      count_inflated_word σ β ℓ hprim hP hlen _ _ _ _ _ _ _ o (hreg j List.mem_cons_self),
      List.countP_cons]
    simp only [decide_eq_true_eq, add_comm]

open Classical in
/-- A signed packet-cut coefficient is the difference of the counts of
actual positioned tiles in the two inflated packets with their given cuts. -/
theorem iterate_packetCutCycle_coeff_nativeTile {ι : Type*} (σ : Substitution) (β : ℝ)
    (ℓ : Letter → ℝ) (hprim : IsPrimitive σ) (hP : IsIrreduciblePisot σ β)
    (hlen : IsPerronLength σ β ℓ) (J K : List ι) (row : ι → Subshift σ × ℝ)
    (k : ι → ℤ) (m : ι → ℕ) (u : ι → Population) (o : ℝ)
    (hreg : ∀ j ∈ J ++ K, nativeVertex σ ℓ (row j) (k j) = o + physicalHeight ℓ (u j))
    (n : ℕ) (v : Population) (i : Letter) :
    let test := fun j => decide (inflatedBlockHasTile σ β ℓ hprim.nonerasing hlen
      (row j) (k j) (m j) n i (β^n*o + physicalHeight ℓ v))
    ((edgeSubstitution σ)^[n] (packetCutCycle (nativeBlockSegments J row k m u)
      (nativeBlockSegments K row k m u)) i).coeff v = (J.countP test : ℚ) - (K.countP test :
          ℚ) := by
  dsimp only
  rw [inflate_packetCutCycle_coeff,
    inflated_packetOccurrences_count σ β ℓ hprim hP hlen J row k m u o
      (fun j hj => hreg j (List.mem_append_left _ hj)),
    inflated_packetOccurrences_count σ β ℓ hprim hP hlen K row k m u o
      (fun j hj => hreg j (List.mem_append_right _ hj))]


end Papers.pisot.Pisot.Native
