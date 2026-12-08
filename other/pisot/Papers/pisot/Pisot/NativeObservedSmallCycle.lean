/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.NativeResidualCover
public import Papers.pisot.Pisot.NeutralCuts

public section

/-! # Extraction of a fixed nonzero small cycle from an actual observed packet pair -/

noncomputable section
namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

open Set Filter MeasureTheory Papers.pisot.Pisot.Geometry
open scoped Topology

/-- A genuine profile discrepancy occurs on the common population grid. -/
theorem grid_of_packet_disagreement {c : ℕ} (σ : Substitution) (ℓ : Letter → ℝ)
    (P Q : Fin c → CoverRow σ) (o u : ℝ) (i : Letter)
    (hP : RowsOnGrid σ ℓ P o) (hQ : RowsOnGrid σ ℓ Q o)
    (h : packetNativeProfile σ ℓ (representedRows σ ℓ P) u i ≠
      packetNativeProfile σ ℓ (representedRows σ ℓ Q) u i) : OnPopulationGrid ℓ o u := by
  classical
  by_contra hn
  have hz (R : Fin c → CoverRow σ) (hr : RowsOnGrid σ ℓ R o) :
      packetNativeProfile σ ℓ (representedRows σ ℓ R) u i = 0 := by
    unfold packetNativeProfile
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro j _ ht
    obtain ⟨k, hk, _⟩ := (nativeTileAt_iff_integer_return σ ℓ (R j) u i).mp ht
    exact hn (hk ▸ hr j k)
  exact h ((hz P hP).trans (hz Q hQ).symm)

/-- The event is required to detect actual labelled tiles, and the sequence
`pair` must project to the genuine inflated packets. Neutral cut times, a
common population grid, a fixed nonzero finite cycle, and its normalized
small-growth bound are consequences. -/
theorem exists_small_cycle_of_observed_packet_pair
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y]
    (φ : Flow ℝ Y) {B : Set Y} (hB : IsClosed B)
    (hnull : ∀ μ : ProbabilityMeasure Y,
      (∀ s : ℝ, MeasurePreserving (φ s) (μ : Measure Y) μ) → (μ : Measure Y) B = 0)
    (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ) (hprim : IsPrimitive σ)
    (hP : IsIrreduciblePisot σ β) (hlen : IsPerronLength σ β ℓ) (d : NativeTorusLift σ β ℓ)
    {c : ℕ} (hc : 0 < c) (P Q : Fin c → Suspension σ ℓ)
    (hphaseP : ∀ j, d.phase (P ⟨0, hc⟩) = d.phase (P j))
    (hphaseQ : ∀ j, d.phase (P ⟨0, hc⟩) = d.phase (Q j))
    (u : ℝ) (i : Letter) (hm : packetNativeProfile σ ℓ P u i ≠ packetNativeProfile σ ℓ Q u i)
    (Pobs Qobs : Y → Fin c → Suspension σ ℓ) (pair : ℕ → Y)
    (hPflow : ∀ t z j, Pobs (φ t z) j = translate σ ℓ t (Pobs z j))
    (hQflow : ∀ t z j, Qobs (φ t z) j = translate σ ℓ t (Qobs z j))
    (hPpair : ∀ n j, Pobs (pair n) j = (nativeInflation σ β ℓ hprim.nonerasing hlen)^[n] (P j))
    (hQpair : ∀ n j, Qobs (pair n) j = (nativeInflation σ β ℓ hprim.nonerasing hlen)^[n] (Q j))
    (hdetect : ∀ z i s, s ∈ Icc (-(ℓ i)) 0 →
      packetNativeProfile σ ℓ (Pobs z) s i ≠ packetNativeProfile σ ℓ (Qobs z) s i → z ∈ B) :
    ∃ C : Chain, C ≠ 0 ∧ boundary C = 0 ∧
      Tendsto (fun n : ℕ ↦ Strip.chainL1 ((edgeSubstitution σ)^[n] C) / β ^ n) atTop (𝓝 0) := by
  classical
  choose p hp using fun j ↦ Quot.exists_rep (P j)
  choose q hq using fun j ↦ Quot.exists_rep (Q j)
  have hl : representedRows σ ℓ p = P := funext hp
  have hr : representedRows σ ℓ q = Q := funext hq
  obtain ⟨a, b, hau, hub, hgoodA, hgoodB, _, _⟩ :=
    exists_two_neutral_cuts φ hB hnull (pair 0) ∅ Set.countable_empty u u
  have hmatch (s : ℝ) (hs : φ s (pair 0) ∉ B) :
      CrossingMultiplicitiesEqual σ ℓ (representedRows σ ℓ p) (representedRows σ ℓ q) s := by
    rw [hl, hr]
    intro z j hz1 hz2
    by_contra hbad
    apply hs
    apply hdetect _ j (z - s) ⟨by linarith, by linarith⟩
    rw [funext (hPflow s (pair 0)), funext (hQflow s (pair 0)), packetProfile_translate σ ℓ hlen.1,
      packetProfile_translate σ ℓ hlen.1, sub_add_cancel, funext (hPpair 0), funext (hQpair 0)]
    exact hbad
  have hA := hmatch a hgoodA
  have hB' := hmatch b hgoodB
  let j₀ : Fin c := ⟨0, hc⟩
  let anchor := crossingParent σ ℓ hlen.1 (p j₀) a
  let o := anchor.1
  have hor := (crossingParent_eq_iff σ ℓ hlen.1 (p j₀) a o anchor.2).mp (by rfl)
  have hgridP := rowsOnGrid_of_same_phase d p (T := P j₀) (fun j ↦ by rw [hl]; exact hphaseP j)
    (show nativeTileAt σ ℓ (P j₀) o anchor.2 from hp j₀ ▸ hor.1)
  have hgridQ := rowsOnGrid_of_same_phase d q (T := P j₀) (fun j ↦ by rw [hr]; exact hphaseQ j)
    (show nativeTileAt σ ℓ (P j₀) o anchor.2 from hp j₀ ▸ hor.1)
  have hm' : packetNativeProfile σ ℓ (representedRows σ ℓ p) u i ≠ packetNativeProfile σ ℓ
      (representedRows σ ℓ q) u i := by rwa [hl, hr]
  let v := gridCoordinate ℓ o u
  have huv : o + physicalHeight ℓ v = u := gridCoordinate_spec (grid_of_packet_disagreement σ ℓ p
      q o u i hgridP hgridQ hm')
  have hab := (hau.trans hub).le
  obtain ⟨hStarts, hEnds⟩ := nativeCutSegments_boundaries σ β ℓ hP hlen p q o a b hab hgridP
      hgridQ hA hB'
  let U := nativeCutSegments σ ℓ hlen.1 p o a b
  let V := nativeCutSegments σ ℓ hlen.1 q o a b
  have hcount : (packetOccurrences U).count (v, i) ≠ (packetOccurrences V).count (v, i) := by
    have h := native_cut_disagreement σ β ℓ hprim hP hlen p q o a b hab hgridP hgridQ hA hB' 0 v i
    simpa only [Function.iterate_zero_apply, pow_zero, one_mul, huv, inflateSegments_zero,
        U, V] using
      h.mpr (by
        simpa only [Function.iterate_zero_apply, pow_zero, one_mul, huv] using
          And.intro (show u ∈ Ico a b from ⟨hau.le, hub⟩) hm')
  let H := Finset.univ.sup' Finset.univ_nonempty ℓ
  have hH (j : Letter) : ℓ j ≤ H := Finset.le_sup' _ (Finset.mem_univ j)
  have hL : 0 < b - o + H := by linarith [hor.2.1, hH 0, hlen.1 0]
  refine ⟨packetCutCycle U V, native_cut_cycle_small_growth σ β ℓ hP hlen U V hStarts hEnds v
      i hcount
    φ hB hnull (b - o + H) hL (fun n ↦ φ (β ^ n * o) (pair n))
    (fun n ↦ Filter.Eventually.of_forall ?_)⟩
  intro t w k hne ht
  exact native_residual_event_cover φ B σ β ℓ hprim hP hlen p q o a b hor.2.1.le hab hgridP
      hgridQ hA hB'
    Pobs Qobs pair hPflow hQflow (fun n j ↦ by rw [hl]; exact hPpair n j)
    (fun n j ↦ by rw [hr]; exact hQpair n j) hdetect H hH n t w k hne ht

end Papers.pisot.Pisot.Native
