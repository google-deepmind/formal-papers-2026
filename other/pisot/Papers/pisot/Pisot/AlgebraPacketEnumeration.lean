/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.AlgebraNativeWindowCut
public import Papers.pisot.Pisot.ObservationFrequency
public import Mathlib.Order.SuccPred.LinearLocallyFinite

public section

/-! The actual superposition of finitely many suspension rows admits a
bi-infinite strictly ordered enumeration of all distinct start positions. -/

noncomputable section

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

open Papers.pisot.Pisot.Geometry

/-- Physical starts of tiles occurring in at least one row of the packet. -/
@[expose] def packetNativeSites (σ : Substitution) (ℓ : Letter → ℝ) {c : ℕ}
    (rows : Fin c → Suspension σ ℓ) : Set ℝ := {s | ∃ r i, nativeTileAt σ ℓ (rows r) s i}

/-- Number of packet rows with a tile of label `i` starting at position `t`. -/
@[expose] def packetNativeProfile (σ : Substitution) (ℓ : Letter → ℝ) {c : ℕ}
    (rows : Fin c → Suspension σ ℓ) (t : ℝ) (i : Letter) : ℕ := by
  classical
  exact (Finset.univ.filter (fun r ↦ nativeTileAt σ ℓ (rows r) t i)).card

theorem packetNativeSites_locally_finite (σ : Substitution) (ℓ : Letter → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) {c : ℕ} (rows : Fin c → Suspension σ ℓ) (a b : ℝ) :
    {s : ℝ | a ≤ s ∧ s ≤ b ∧ s ∈ packetNativeSites σ ℓ rows}.Finite := by
  let F (r : Fin c) (i : Letter) := {s : ℝ | |s| ≤ |a|+|b| ∧ nativeTileAt σ ℓ (rows r) s i}
  have hfin : (⋃ r, ⋃ i, F r i).Finite := Set.finite_iUnion fun r ↦ Set.finite_iUnion fun i ↦
    finite_native_starts_in_window σ ℓ hℓ (rows r) (|a|+|b|) i
  apply hfin.subset
  rintro s ⟨ha,hb,r,i,hs⟩
  refine Set.mem_iUnion.mpr ⟨r,Set.mem_iUnion.mpr ⟨i,?_⟩⟩
  refine ⟨abs_le.mpr ⟨?_,?_⟩,hs⟩
  · linarith [neg_abs_le a, abs_nonneg b]
  · linarith [le_abs_self b, abs_nonneg a]

theorem packetNativeSites_unbounded (σ : Substitution) (ℓ : Letter → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) {c : ℕ} (hc : 0 < c) (rows : Fin c → Suspension σ ℓ) (a : ℝ) :
    (∃ s ∈ packetNativeSites σ ℓ rows, s < a) ∧ (∃ t ∈ packetNativeSites σ ℓ rows, a < t) := by
  let r : Fin c := ⟨0,hc⟩
  obtain ⟨p,hp⟩ : ∃ p : CoverRow σ, Quot.mk (roofRelation σ ℓ) p = rows r := Quot.exists_rep _
  have hsite (k : ℤ) : nativeVertex σ ℓ p k ∈ packetNativeSites σ ℓ rows := by
    refine ⟨r,nativeVertexLabel σ ℓ p k,?_⟩
    rw [← hp]
    exact (nativeTileAt_iff_integer_return σ ℓ p _ _).mpr ⟨k,rfl,rfl⟩
  let k := firstNativeStart σ ℓ hℓ p a
  let l := firstNativeStart σ ℓ hℓ p (a+1)
  refine ⟨⟨_,hsite (k-1),?_⟩,⟨_,hsite l,?_⟩⟩
  · rw [← not_le, ← firstNativeStart_le_iff]
    change ¬ k ≤ k-1
    omega
  · have hh : a+1 ≤ nativeVertex σ ℓ p l := (firstNativeStart_le_iff σ ℓ hℓ p _ _).mp le_rfl
    linarith

/-- No discreteness constant for the union is assumed. Positivity of the roof,
finiteness of the packet, and an unbounded row construct the enumeration. -/
theorem exists_packet_site_enumeration (σ : Substitution) (ℓ : Letter → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) {c : ℕ} (hc : 0 < c) (rows : Fin c → Suspension σ ℓ) :
    ∃ x : ℤ → ℝ, StrictMono x ∧ Set.range x = packetNativeSites σ ℓ rows := by
  classical
  let S := packetNativeSites σ ℓ rows
  have hU := packetNativeSites_unbounded σ ℓ hℓ hc rows
  obtain ⟨s,hs,_⟩ := (hU 0).1
  let : Nonempty S := ⟨⟨s,hs⟩⟩
  let : NoMaxOrder S := ⟨fun z ↦ by
    obtain ⟨t,ht,hz⟩ := (hU z.val).2
    exact ⟨⟨t,ht⟩,hz⟩⟩
  let : NoMinOrder S := ⟨fun z ↦ by
    obtain ⟨t,ht,hz⟩ := (hU z.val).1
    exact ⟨⟨t,ht⟩,hz⟩⟩
  let : LocallyFiniteOrder S := LocallyFiniteOrder.ofFiniteIcc (fun a b ↦ by
    have hF := (packetNativeSites_locally_finite σ ℓ hℓ rows a.val b.val).preimage
      ((Subtype.val_injective : Function.Injective (Subtype.val : S → ℝ)).injOn)
    exact hF.subset (fun z hz ↦ ⟨hz.1,hz.2,z.property⟩))
  let := LinearLocallyFiniteOrder.succOrder S
  let := LinearLocallyFiniteOrder.predOrder S
  let e : ℤ ≃o S := orderIsoIntOfLinearSuccPredArch.symm
  refine ⟨fun n ↦ (e n).val, fun _ _ h ↦ e.strictMono h, ?_⟩
  ext t
  constructor
  · rintro ⟨j,rfl⟩
    exact (e j).property
  · intro ht
    refine ⟨e.symm ⟨t,ht⟩,?_⟩
    simp

/-- A half-open prefix of the complete site enumeration counts all native
labels with multiplicity, including coincident starts from different rows. -/
theorem prefixMarkCount_packetNativeProfile (σ : Substitution) (ℓ : Letter → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) {c : ℕ} (rows : Fin c → Suspension σ ℓ)
    (x : ℤ → ℝ) (hx : StrictMono x) (hfull : Set.range x = packetNativeSites σ ℓ rows)
    (n : ℕ) (i : Letter) :
    Papers.pisot.Pisot.Observation.prefixMarkCount (fun j ↦ packetNativeProfile σ ℓ rows
        (x j)) id n i =
      ∑ r : Fin c, (nativeIcoPoints σ ℓ hℓ (rows r) (x 0) (x n) i).card := by
  classical
  let T (r : Fin c) := (Finset.range n).filter (fun j : ℕ ↦ nativeTileAt σ ℓ (rows r) (x j) i)
  let X : ℕ → ℝ := fun j ↦ x (j : ℤ)
  have hX : Function.Injective X := fun a b hab ↦ by
    have h := hx.injective hab
    exact_mod_cast h
  have hT (r : Fin c) : nativeIcoPoints σ ℓ hℓ (rows r) (x 0) (x n) i = (T r).image X := by
    ext s
    rw [mem_nativeIcoPoints σ ℓ hℓ (rows r) (x 0) (x n) i s, Finset.mem_image]
    constructor
    · rintro ⟨ha,hb,hs⟩
      have hmember : s ∈ packetNativeSites σ ℓ rows := ⟨r,i,hs⟩
      obtain ⟨j,hj⟩ : s ∈ Set.range x := hfull ▸ hmember
      rw [← hj] at ha hb hs
      have hj0 := hx.le_iff_le.mp ha
      have hjn := hx.lt_iff_lt.mp hb
      have hcast : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj0
      refine ⟨j.toNat, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩,?_⟩
      · simpa only [hcast] using hs
      · simpa only [X,hcast] using hj
    · rintro ⟨j,hj,rfl⟩
      obtain ⟨hj,ht⟩ := Finset.mem_filter.mp hj
      have hjn := Finset.mem_range.mp hj
      exact ⟨hx.monotone (by omega),hx (by exact_mod_cast hjn),ht⟩
  have hcard (r : Fin c) : (nativeIcoPoints σ ℓ hℓ (rows r) (x 0) (x n) i).card =
      ∑ j ∈ Finset.range n, if nativeTileAt σ ℓ (rows r) (x (j:ℤ)) i then 1 else 0 := by
    rw [hT,Finset.card_image_of_injective _ hX,Finset.sum_boole]
    rfl
  simp_rw [hcard]
  rw [Finset.sum_comm]
  simp [Papers.pisot.Pisot.Observation.prefixMarkCount, packetNativeProfile]

end Papers.pisot.Pisot.Native
