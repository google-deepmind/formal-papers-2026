/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.AlgebraNativeStartAgreement
public import Papers.pisot.Pisot.AlgebraNativeNonempty
public import Mathlib.Order.Int.LeastGreatest

public section

/-! Exact counts of starts in a physical half-open interval of a native row. -/

noncomputable section

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

open Papers.pisot.Pisot.Geometry

theorem vertexLowerGrowth (σ : Substitution) (ℓ : Letter → ℝ) (p : CoverRow σ)
    (m : ℝ) (hm : ∀ i, m ≤ ℓ i) (k : ℤ) (n : ℕ) :
    nativeVertex σ ℓ p k + (n : ℝ)*m ≤ nativeVertex σ ℓ p (k+(n : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, Nat.cast_succ, ← add_assoc, nativeVertex_succ]
    linarith [hm (nativeVertexLabel σ ℓ p (k+n))]

theorem exists_first_native_start (σ : Substitution) (ℓ : Letter → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) (p : CoverRow σ) (a : ℝ) :
    ∃ k : ℤ, a ≤ nativeVertex σ ℓ p k ∧ ∀ j, a ≤ nativeVertex σ ℓ p j → k ≤ j := by
  let m := Finset.univ.inf' Finset.univ_nonempty ℓ
  have hm : 0 < m := (Finset.lt_inf'_iff _).mpr (fun i _ ↦ hℓ i)
  have hlo (i : Letter) : m ≤ ℓ i := Finset.inf'_le _ (Finset.mem_univ i)
  obtain ⟨N, hN⟩ := exists_nat_gt ((|nativeVertex σ ℓ p 0 - a| + 1) / m)
  have hNm := (div_lt_iff₀ hm).mp hN
  have hleft := vertexLowerGrowth σ ℓ p m hlo (-(N : ℤ)) N
  have hright := vertexLowerGrowth σ ℓ p m hlo 0 N
  simp only [neg_add_cancel, zero_add] at hleft hright
  have hs := strictMono_nativeVertex σ ℓ hℓ p
  apply Int.exists_least_of_bdd
  · refine ⟨-(N : ℤ), fun j hj ↦ hs.le_iff_le.mp ?_⟩
    linarith [le_abs_self (nativeVertex σ ℓ p 0 - a)]
  · refine ⟨N, ?_⟩
    linarith [neg_le_abs (nativeVertex σ ℓ p 0 - a)]

/-- Index of the first tile start at or to the right of the given cut. -/
def firstNativeStart (σ : Substitution) (ℓ : Letter → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (p : CoverRow σ) (a : ℝ) : ℤ := (exists_first_native_start σ ℓ hℓ p a).choose

theorem firstNativeStart_le_iff (σ : Substitution) (ℓ : Letter → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (p : CoverRow σ) (a : ℝ) (j : ℤ) :
    firstNativeStart σ ℓ hℓ p a ≤ j ↔ a ≤ nativeVertex σ ℓ p j := by
  obtain ⟨hle, hmin⟩ := (exists_first_native_start σ ℓ hℓ p a).choose_spec
  exact ⟨fun h ↦ hle.trans ((strictMono_nativeVertex σ ℓ hℓ p).monotone h), hmin j⟩

theorem firstNativeStart_mono (σ : Substitution) (ℓ : Letter → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (p : CoverRow σ) : Monotone (firstNativeStart σ ℓ hℓ p) := by
  intro a b hab
  apply (firstNativeStart_le_iff σ ℓ hℓ p a _).mpr
  exact hab.trans ((firstNativeStart_le_iff σ ℓ hℓ p b _).mp le_rfl)

theorem firstNativeStart_overshoot (σ : Substitution) (ℓ : Letter → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (p : CoverRow σ) (a : ℝ) (H : ℝ) (hH : ∀ i, ℓ i ≤ H) :
    |nativeVertex σ ℓ p (firstNativeStart σ ℓ hℓ p a) - a| ≤ H := by
  let k := firstNativeStart σ ℓ hℓ p a
  have hlo : a ≤ nativeVertex σ ℓ p k := (firstNativeStart_le_iff σ ℓ hℓ p a k).mp le_rfl
  have hpre : nativeVertex σ ℓ p (k-1) < a := by
    rw [← not_le, ← firstNativeStart_le_iff]
    change ¬ k ≤ k - 1
    omega
  have hs := nativeVertex_succ σ ℓ p (k-1)
  simp only [sub_add_cancel] at hs
  change |nativeVertex σ ℓ p k - a| ≤ H
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith [hH (nativeVertexLabel σ ℓ p (k-1))]

theorem nativeVertex_block_length (σ : Substitution) (ℓ : Letter → ℝ)
    (p : CoverRow σ) (k : ℤ) (n : ℕ) :
    nativeVertex σ ℓ p (k+(n : ℤ)) = nativeVertex σ ℓ p k +
      physicalHeight ℓ (population (block p.1.val k n)) := by
  induction n with
  | zero => simp [block, population]
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, nativeVertex_succ, ih,
      block_split, population_append, map_add, nativeVertexLabel_eq_symbol]
    simp [block, population, add_assoc]

/-- Geometric positions of all tiles of the requested label whose left
endpoint belongs to the half-open window. Includes multiplicity one for each
row; finite packets can contain the same start in different rows. -/
def nativeIcoPoints (σ : Substitution) (ℓ : Letter → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (z : Suspension σ ℓ) (a b : ℝ) (i : Letter) : Finset ℝ := by
  classical
  exact (finite_native_starts_in_window σ ℓ hℓ z (|a|+|b|) i).toFinset.filter
    (fun s ↦ a ≤ s ∧ s < b)

@[simp] theorem mem_nativeIcoPoints (σ : Substitution) (ℓ : Letter → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (z : Suspension σ ℓ) (a b : ℝ) (i : Letter) (s : ℝ) :
    s ∈ nativeIcoPoints σ ℓ hℓ z a b i ↔ a ≤ s ∧ s < b ∧ nativeTileAt σ ℓ z s i := by
  classical
  simp only [nativeIcoPoints, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨_, hs⟩, ha, hb⟩
    exact ⟨ha,hb,hs⟩
  · rintro ⟨ha,hb,hs⟩
    refine ⟨⟨abs_le.mpr ⟨?_,?_⟩, hs⟩, ha, hb⟩
    · linarith [neg_abs_le a, abs_nonneg b]
    · linarith [le_abs_self b, abs_nonneg a]

theorem count_block_eq_filter_card (x : ℤ → Letter) (k : ℤ) (n : ℕ) (i : Letter) :
    (block x k n).count i = ((Finset.range n).filter (fun j : ℕ ↦ x (k+(j:ℤ)) = i)).card := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    rw [block_split, List.count_append, ih, Finset.range_add_one,
      Finset.filter_insert]
    by_cases h : x (k+(n:ℤ)) = i <;> simp [block, h]

/-- This identifies an actual set of real positions with the exact subword
between the first vertices on or after the two endpoints. -/
theorem nativeIcoPoints_card_eq_block (σ : Substitution) (ℓ : Letter → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) (p : CoverRow σ) (a b : ℝ) (hab : a ≤ b) (i : Letter) :
    let k := firstNativeStart σ ℓ hℓ p a
    let l := firstNativeStart σ ℓ hℓ p b
    (nativeIcoPoints σ ℓ hℓ (Quot.mk (roofRelation σ ℓ) p) a b i).card =
      (block p.1.val k (l-k).toNat).count i := by
  classical
  let k := firstNativeStart σ ℓ hℓ p a
  let l := firstNativeStart σ ℓ hℓ p b
  have hkl : k ≤ l := firstNativeStart_mono σ ℓ hℓ p hab
  let n := (l-k).toNat
  let I := (Finset.range n).filter (fun j : ℕ ↦ p.1.val (k+(j:ℤ)) = i)
  let v : ℕ → ℝ := fun j ↦ nativeVertex σ ℓ p (k+j)
  have he : nativeIcoPoints σ ℓ hℓ (Quot.mk (roofRelation σ ℓ) p) a b i = I.image v := by
    ext s
    rw [mem_nativeIcoPoints σ ℓ hℓ (Quot.mk (roofRelation σ ℓ) p) a b i s, Finset.mem_image]
    constructor
    · rintro ⟨ha, hb, ht⟩
      obtain ⟨j, hj, hi⟩ := (nativeTileAt_iff_integer_return σ ℓ p s i).mp ht
      change nativeVertex σ ℓ p j = s at hj
      change nativeVertexLabel σ ℓ p j = i at hi
      rw [nativeVertexLabel_eq_symbol] at hi
      have h₁ : k ≤ j := (firstNativeStart_le_iff σ ℓ hℓ p a j).mpr (hj ▸ ha)
      have h₂ : j < l := lt_of_not_ge fun h ↦ (not_le_of_gt hb) (hj ▸
        (firstNativeStart_le_iff σ ℓ hℓ p b j).mp h)
      have hj' : k + ((j-k).toNat:ℤ) = j := by omega
      refine ⟨(j-k).toNat, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [n]; omega),
          ?_⟩, ?_⟩
      · simpa only [hj'] using hi
      · simpa only [v, hj'] using hj
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨hd₁, hd₂⟩ := Finset.mem_filter.mp hd
      have hd' : d < (l-k).toNat := Finset.mem_range.mp hd₁
      refine ⟨(firstNativeStart_le_iff σ ℓ hℓ p a _).mp (show k ≤ k+(d:ℤ) by omega),
        lt_of_not_ge (fun h ↦ ?_), (nativeTileAt_iff_integer_return σ ℓ p _ i).mpr ⟨k+d,rfl,?_⟩⟩
      · have he' : l ≤ k+(d:ℤ) := (firstNativeStart_le_iff σ ℓ hℓ p b _).mpr h
        omega
      · change nativeVertexLabel σ ℓ p (k+d) = i
        rwa [nativeVertexLabel_eq_symbol]
  have hv : Function.Injective v := by
    intro u t huv
    have hh : k+(u:ℤ)=k+(t:ℤ) := (strictMono_nativeVertex σ ℓ hℓ p).injective huv
    omega
  change (nativeIcoPoints σ ℓ hℓ (Quot.mk (roofRelation σ ℓ) p) a b i).card =
    (block p.1.val k n).count i
  rw [he, Finset.card_image_of_injective _ hv]
  exact (count_block_eq_filter_card p.1.val k n i).symm

end Papers.pisot.Pisot.Native
