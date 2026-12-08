/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.NativeCutResidual
public import Papers.pisot.Pisot.NativeSmallCycle
public import Papers.pisot.Pisot.ObservationEndpoints

public section

/-! # Physical support and event coverage for every residual native cut tile -/

noncomputable section
namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

open Set Function Filter MeasureTheory Papers.pisot.Pisot.Geometry
open scoped Topology

theorem packetProfile_translate {c : ℕ} (σ : Substitution) (ℓ : Letter → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) (R : Fin c → Suspension σ ℓ) (t s : ℝ) (i : Letter) :
    packetNativeProfile σ ℓ (fun j ↦ translate σ ℓ t (R j)) s i =
      packetNativeProfile σ ℓ R (s+t) i := by
  unfold packetNativeProfile
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Observation.nativeTileAt_translate_iff σ ℓ hℓ]

@[simp] theorem inflateSegments_zero (σ : Substitution) (P : List RegisteredSegment) :
    inflateSegments σ 0 P = P := by
  unfold inflateSegments
  exact List.map_id P

/-- A nonzero signed residual occurs in the common physical cut and is a
literal tile multiplicity difference between the full inflated native rows. -/
theorem native_cut_disagreement {c : ℕ} (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hprim : IsPrimitive σ) (hP : IsIrreduciblePisot σ β) (hlen : IsPerronLength σ β ℓ)
    (P Q : Fin c → CoverRow σ) (o a b : ℝ) (hab : a ≤ b)
    (hgridP : RowsOnGrid σ ℓ P o) (hgridQ : RowsOnGrid σ ℓ Q o)
    (ha : CrossingMultiplicitiesEqual σ ℓ (representedRows σ ℓ P) (representedRows σ ℓ Q) a)
    (hb : CrossingMultiplicitiesEqual σ ℓ (representedRows σ ℓ P) (representedRows σ ℓ Q) b)
    (n : ℕ) (v : Population) (i : Letter) :
    let s := β ^ n*o + physicalHeight ℓ v
    let full := fun (R : Fin c → CoverRow σ) ↦ packetNativeProfile σ ℓ
      (fun j ↦ (nativeInflation σ β ℓ hprim.nonerasing hlen)^[n] (representedRows σ ℓ R j)) s i
    let cut := fun (R : Fin c → CoverRow σ) ↦ (packetOccurrences
      (inflateSegments σ n (nativeCutSegments σ ℓ hlen.1 R o a b))).count (v, i)
    cut P ≠ cut Q ↔ s ∈ Ico (β ^ n * a) (β ^ n * b) ∧ full P ≠ full Q := by
  dsimp only
  have he := inflated_cut_count_difference σ β ℓ hprim hP hlen P Q o a b hab hgridP hgridQ ha
      hb n v i
  dsimp only at he
  split_ifs at he with hin
  · simp only [hin, true_and]
    omega
  · simp only [hin, false_and, iff_false, not_not]
    omega

/-- At a point of a tile interval the translated relative start is in
`[-ℓ i, 0]`. All such points lie in one fixed multiple of the inflated
physical window, uniformly in the iteration. -/
theorem native_residual_window_bounds (β : ℝ) (hβ : 1 < β) (ℓ : Letter → ℝ)
    (H : ℝ) (hH : ∀ i, ℓ i ≤ H) (o a b : ℝ) (ho : o ≤ a)
    (n : ℕ) (v : Population) (i : Letter) (t : ℝ)
    (hs : β ^ n * o + physicalHeight ℓ v ∈ Ico (β ^ n * a) (β ^ n * b))
    (ht : t ∈ tileInterval ℓ v i) (hH0 : 0 ≤ H) :
    t ∈ Ioc 0 ((b - o + H) * β ^ n) ∧ physicalHeight ℓ v - t ∈ Icc (-(ℓ i)) 0 := by
  have hp : 0 < β ^ n := pow_pos (lt_trans zero_lt_one hβ) n
  have hpow : 1 ≤ β ^ n := one_le_pow₀ hβ.le
  have hleft := (mul_le_mul_of_nonneg_left ho hp.le).trans hs.1
  have hright := hs.2
  change physicalHeight ℓ v < t ∧ t ≤ physicalHeight ℓ v + ℓ i at ht
  have hHH := mul_le_mul_of_nonneg_left hpow hH0
  constructor
  · constructor
    · linarith [ht.1]
    · nlinarith [ht.2, hH i]
  · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- The input event detects an actual unequal covering tile. The output
is coverage of every genuine residual Laurent coefficient, including
points on the right endpoint of its physical interval. -/
theorem native_residual_event_cover {Y : Type*} [TopologicalSpace Y]
    (φ : Flow ℝ Y) (B : Set Y) {c : ℕ} (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hprim : IsPrimitive σ) (hP : IsIrreduciblePisot σ β) (hlen : IsPerronLength σ β ℓ)
    (P Q : Fin c → CoverRow σ) (o a b : ℝ) (ho : o ≤ a) (hab : a ≤ b)
    (hgridP : RowsOnGrid σ ℓ P o) (hgridQ : RowsOnGrid σ ℓ Q o)
    (ha : CrossingMultiplicitiesEqual σ ℓ (representedRows σ ℓ P) (representedRows σ ℓ Q) a)
    (hb : CrossingMultiplicitiesEqual σ ℓ (representedRows σ ℓ P) (representedRows σ ℓ Q) b)
    (Pobs Qobs : Y → Fin c → Suspension σ ℓ) (pair : ℕ → Y)
    (hPflow : ∀ t z j, Pobs (φ t z) j = translate σ ℓ t (Pobs z j))
    (hQflow : ∀ t z j, Qobs (φ t z) j = translate σ ℓ t (Qobs z j))
    (hPpair : ∀ n j, Pobs (pair n) j = (nativeInflation σ β ℓ hprim.nonerasing hlen)^[n]
        (representedRows σ ℓ P j))
    (hQpair : ∀ n j, Qobs (pair n) j = (nativeInflation σ β ℓ hprim.nonerasing hlen)^[n]
        (representedRows σ ℓ Q j))
    (hdetect : ∀ z i u, u ∈ Icc (-(ℓ i)) 0 →
      packetNativeProfile σ ℓ (Pobs z) u i ≠ packetNativeProfile σ ℓ (Qobs z) u i → z ∈ B)
    (H : ℝ) (hH : ∀ i, ℓ i ≤ H) (n : ℕ) (t : ℝ) (v : Population) (i : Letter)
    (hneq : (packetOccurrences (inflateSegments σ n (nativeCutSegments σ ℓ hlen.1 P o a
        b))).count (v, i) ≠
      (packetOccurrences (inflateSegments σ n (nativeCutSegments σ ℓ hlen.1 Q o a b))).count (v, i))
    (ht : t ∈ tileInterval ℓ v i) :
    t ∈ orbitWindowEvent φ B ((b - o + H) * β ^ n) (φ (β ^ n*o) (pair n)) := by
  obtain ⟨hin, hfull⟩ := (native_cut_disagreement σ β ℓ hprim hP hlen P Q o a b hab hgridP hgridQ
      ha hb n v i).1 hneq
  have hw := native_residual_window_bounds β hP.2.1 ℓ H hH o a b ho n v i t hin ht
      ((hlen.1 0).le.trans (hH 0))
  refine ⟨hw.1, ?_⟩
  change φ t (φ (β ^ n*o) (pair n)) ∈ B
  rw [← φ.map_add]
  apply hdetect _ i (physicalHeight ℓ v - t) hw.2
  have hpRows := funext (hPflow (t + β ^ n*o) (pair n))
  have hqRows := funext (hQflow (t + β ^ n*o) (pair n))
  rw [hpRows, hqRows, packetProfile_translate σ ℓ hlen.1, packetProfile_translate σ ℓ hlen.1,
    funext (hPpair n), funext (hQpair n), show physicalHeight ℓ v - t + (t + β ^ n*o) = β ^ n*o +
        physicalHeight ℓ v by ring]
  exact hfull

end Papers.pisot.Pisot.Native
