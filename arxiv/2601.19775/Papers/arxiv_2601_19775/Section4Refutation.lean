module

/-
Released under Apache 2.0 license as described in the file LICENSE.
Source paper attribution (adapted work):
   Adapted from: Beth Bjorkman, Sean English, Johnathan Koch, "Cost-Benefit Analysis for PMU
   Placement in Power Grids", arXiv:2601.19775v1, https://arxiv.org/abs/2601.19775. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: finite counterexample
   construction and formal refutation of the Section 4 conjecture in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_19775.G24Graph
public import Papers.arxiv_2601_19775.SquareGridBounds

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Refutation of the Section 4 Conjecture and `β`-Best Threshold (`arXiv:2601.19775v1`)

Completes the certification of `g24Graph` (`g24Graph_minFortNumber : g24Graph.minFortNumber = 6`)
and proves under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) that:

1. `not_largeMinFortMarginalObsConjecture : ¬ SimpleGraph.LargeMinFortMarginalObsConjecture`:
   `g24Graph` is connected with minimum degree `4`, `g24Graph.minFortNumber = 6 ≥ 4`,
   `g24Graph.powerDomNumber = 3`, yet `marginalObs g24Graph 2 = 18 - 15 = 3 < 4`.
2. `section_4_conditional_hypothesis_vacuous`: consequently, every conditional implication
   assuming `SimpleGraph.LargeMinFortMarginalObsConjecture` (including
   `largeMinFortMarginalObsConjecture_four_le_marginalObs` and `section_4_conditional_isBetaBest`)
   has an unsatisfiable hypothesis.
3. `not_section_4_beta_threshold_unconditional`: the unconditional Section 4 `β`-best threshold
   statement itself is false even for connected simple graphs with minimum degree `≥ 4`,
   `minFortNumber ≥ 4`, and `powerDomNumber ≥ 2` (on `g24Graph`, the threshold evaluates to `1 / 5`,
   yet placing a single PMU at `0` has cost `1 + 9 β < 3` for every `β < 2 / 9`).
-/

public section

namespace Papers.arxiv_2601_19775

open SimpleGraph



/-! ### 4. Minimum Fort Number `minFortNumber g24Graph = 6` -/

/-- The 6-vertex fort `{0, 13, 14, 15, 22, 23}` of `g24Graph`. -/
def g24F6Mask : ℕ := 12640257

/-- Upper bound `minFortNumber g24Graph ≤ 6`. -/
theorem g24Graph_minFortNumber_le_six : minFortNumber g24Graph ≤ 6 := by
  have hfort : g24IsFortMask g24F6Mask = true := by decide
  have hcard : g24MaskCard g24F6Mask = 6 := by decide
  have hle := g24Graph.minFortNumber_le_of_isFort (g24Graph_isFort_maskToSet hfort)
  rwa [g24Graph_ncard_maskToSet, hcard] at hle

/-- Depth-`k` binary tree traversal over all `k`-bit masks with Hamming weight `≤ rem`. -/
def g24ForAllSubsetsLe : ℕ → ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, _, acc, p => p acc
  | k + 1, rem, acc, p =>
      g24ForAllSubsetsLe k rem acc p &&
        match rem with
        | 0 => true
        | r + 1 => g24ForAllSubsetsLe k r (acc ||| (1 <<< k)) p

/-- Bitmask encoding `{i < k | f i = true}`. -/
def g24SubMask (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if f k then g24SubMask f k ||| (1 <<< k) else g24SubMask f k

/-- Number of indices `i < k` with `f i = true`. -/
def g24SubCount (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (if f k then 1 else 0) + g24SubCount f k

private lemma forAllSubsetsLe_subMask (f : ℕ → Bool) :
    ∀ {k rem acc : ℕ} {p : ℕ → Bool},
      g24ForAllSubsetsLe k rem acc p = true →
      g24SubCount f k ≤ rem →
      p (acc ||| g24SubMask f k) = true
  | 0, _, _, _, h, _ => by simpa [g24ForAllSubsetsLe, g24SubMask] using h
  | k + 1, rem, acc, p, h, hc => by
      simp only [g24ForAllSubsetsLe, Bool.and_eq_true] at h
      by_cases hfk : f k = true
      · simp only [g24SubMask, g24SubCount, hfk, ↓reduceIte] at hc ⊢
        cases rem with
        | zero => omega
        | succ r =>
          have hrec := forAllSubsetsLe_subMask f h.2 (by omega)
          have heq : (acc ||| 1 <<< k) ||| g24SubMask f k =
            acc ||| (g24SubMask f k ||| 1 <<< k) := by
            rw [Nat.or_assoc, Nat.or_comm (1 <<< k) (g24SubMask f k)]
          rwa [heq] at hrec
      · simp only [g24SubMask, g24SubCount, hfk, Bool.false_eq_true, ↓reduceIte, zero_add] at hc ⊢
        exact forAllSubsetsLe_subMask f h.1 hc

private lemma testBit_subMask (f : ℕ → Bool) :
    ∀ (k i : ℕ), (g24SubMask f k).testBit i = (decide (i < k) && f i)
  | 0, i => by simp [g24SubMask]
  | k + 1, i => by
      by_cases hfk : f k = true
      · simp only [g24SubMask, hfk, ↓reduceIte, Nat.testBit_or, testBit_subMask f k i,
          Nat.testBit_shiftLeft]
        by_cases hik : i = k
        · subst hik
          simp [hfk]
        · by_cases hlt : i < k
          · have hlt' : i < k + 1 := by omega
            have hge : ¬ k ≤ i := by omega
            simp [hlt, hlt', hge]
          · have hlt' : ¬ i < k + 1 := by omega
            have hbit1 : (1 : ℕ).testBit (i - k) = false := by
              cases hm : i - k with
              | zero => omega
              | succ m => simp [Nat.testBit_succ]
            simp [hlt, hlt', hbit1]
      · have hfk' : f k = false := Bool.eq_false_iff.mpr hfk
        simp only [g24SubMask, hfk', Bool.false_eq_true, ↓reduceIte, testBit_subMask f k i]
        by_cases hik : i = k
        · subst hik
          simp [hfk']
        · by_cases hlt : i < k
          · have hlt' : i < k + 1 := by omega
            simp [hlt, hlt']
          · have hlt' : ¬ i < k + 1 := by omega
            simp [hlt, hlt']

private lemma not_isFort_of_unique_nbr {F : Finset (Fin 24)} {x y : Fin 24}
    (hx : x ∉ F) (hy : y ∈ F) (hxy : g24Graph.Adj x y)
    (huniq : ∀ z ∈ F, g24Graph.Adj x z → z = y) :
    ¬ IsFort g24Graph (F : Set (Fin 24)) := by
  intro hF
  obtain ⟨z, hzF, hzy, hxz⟩ := hF.exists_ne_adj hx hy hxy
  exact hzy (huniq z hzF hxz)

/-- Partition of `Fin 24 \ {0}` into lines `L = {1..12}`, points `P = {13..21}`,
and guards `T = {22, 23}`. -/
private def g24LSet : Finset (Fin 24) := {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12}
private def g24PSet : Finset (Fin 24) := {13, 14, 15, 16, 17, 18, 19, 20, 21}
private def g24TSet : Finset (Fin 24) := {22, 23}

private lemma vertex_partition (v : Fin 24) :
    v = 0 ∨ v ∈ g24LSet ∨ v ∈ g24PSet ∨ v ∈ g24TSet := by
  decide +revert

private lemma card_partition_of_mem_zero {F : Finset (Fin 24)} (h0 : (0 : Fin 24) ∈ F) :
    (F ∩ g24LSet).card + (F ∩ g24PSet).card + (F ∩ g24TSet).card + 1 = F.card := by
  have hunion : F = (F ∩ g24LSet) ∪ (F ∩ g24PSet) ∪ (F ∩ g24TSet) ∪ {0} := by
    ext v
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_singleton]
    constructor
    · intro hv
      rcases vertex_partition v with rfl | hL | hP | hT
      · exact Or.inr rfl
      · exact Or.inl (Or.inl (Or.inl ⟨hv, hL⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨hv, hP⟩))
      · exact Or.inl (Or.inr ⟨hv, hT⟩)
    · rintro (((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) | rfl)
      · exact hv
      · exact hv
      · exact hv
      · exact h0
  have hdLP : Disjoint (F ∩ g24LSet) (F ∩ g24PSet) :=
    Finset.disjoint_left.mpr fun v h1 h2 ↦
      (by decide : ∀ w : Fin 24, w ∈ g24LSet → w ∉ g24PSet) v (Finset.mem_inter.mp h1).2
        (Finset.mem_inter.mp h2).2
  have hdLPT : Disjoint ((F ∩ g24LSet) ∪ (F ∩ g24PSet)) (F ∩ g24TSet) :=
    Finset.disjoint_left.mpr fun v h1 h2 ↦ by
      have hT := (Finset.mem_inter.mp h2).2
      rcases Finset.mem_union.mp h1 with hL | hP
      · exact (by decide : ∀ w : Fin 24, w ∈ g24LSet → w ∉ g24TSet) v (Finset.mem_inter.mp hL).2 hT
      · exact (by decide : ∀ w : Fin 24, w ∈ g24PSet → w ∉ g24TSet) v (Finset.mem_inter.mp hP).2 hT
  have hd0 : Disjoint ((F ∩ g24LSet) ∪ (F ∩ g24PSet) ∪ (F ∩ g24TSet)) ({0} : Finset (Fin 24)) :=
    Finset.disjoint_left.mpr fun v h1 h2 ↦ by
      rw [Finset.mem_singleton.mp h2] at h1
      rcases Finset.mem_union.mp h1 with hLP | hT
      · rcases Finset.mem_union.mp hLP with hL | hP
        · exact (by decide : (0 : Fin 24) ∉ g24LSet) (Finset.mem_inter.mp hL).2
        · exact (by decide : (0 : Fin 24) ∉ g24PSet) (Finset.mem_inter.mp hP).2
      · exact (by decide : (0 : Fin 24) ∉ g24TSet) (Finset.mem_inter.mp hT).2
  conv_rhs => rw [hunion]
  rw [Finset.card_union_of_disjoint hd0, Finset.card_union_of_disjoint hdLPT,
    Finset.card_union_of_disjoint hdLP, Finset.card_singleton]

private lemma card_partition_of_not_mem_zero {F : Finset (Fin 24)} (h0 : (0 : Fin 24) ∉ F) :
    (F ∩ g24LSet).card + (F ∩ g24PSet).card + (F ∩ g24TSet).card = F.card := by
  have hunion : F = (F ∩ g24LSet) ∪ (F ∩ g24PSet) ∪ (F ∩ g24TSet) := by
    ext v
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hv
      rcases vertex_partition v with rfl | hL | hP | hT
      · exact (h0 hv).elim
      · exact Or.inl (Or.inl ⟨hv, hL⟩)
      · exact Or.inl (Or.inr ⟨hv, hP⟩)
      · exact Or.inr ⟨hv, hT⟩
    · rintro ((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv
  have hdLP : Disjoint (F ∩ g24LSet) (F ∩ g24PSet) :=
    Finset.disjoint_left.mpr fun v h1 h2 ↦
      (by decide : ∀ w : Fin 24, w ∈ g24LSet → w ∉ g24PSet) v (Finset.mem_inter.mp h1).2
        (Finset.mem_inter.mp h2).2
  have hdLPT : Disjoint ((F ∩ g24LSet) ∪ (F ∩ g24PSet)) (F ∩ g24TSet) :=
    Finset.disjoint_left.mpr fun v h1 h2 ↦ by
      have hT := (Finset.mem_inter.mp h2).2
      rcases Finset.mem_union.mp h1 with hL | hP
      · exact (by decide : ∀ w : Fin 24, w ∈ g24LSet → w ∉ g24TSet) v (Finset.mem_inter.mp hL).2 hT
      · exact (by decide : ∀ w : Fin 24, w ∈ g24PSet → w ∉ g24TSet) v (Finset.mem_inter.mp hP).2 hT
  conv_rhs => rw [hunion]
  rw [Finset.card_union_of_disjoint hdLPT, Finset.card_union_of_disjoint hdLP]

/-- Lines in `g24LSet` equal to or adjacent to `v`. -/
private def coverL (v : Fin 24) : Finset (Fin 24) :=
  g24LSet.filter (fun a ↦ a = v ∨ g24Graph.Adj a v)

/-- **Case 1 (`0 ∈ F`)**: no fort of `g24Graph` containing the hub `0` has cardinality `≤ 5`. -/
private lemma no_small_fort_zero_mem {F : Finset (Fin 24)} (hcard : F.card ≤ 5)
    (h0 : (0 : Fin 24) ∈ F) : ¬ IsFort g24Graph (F : Set (Fin 24)) := by
  intro hF
  set FL := F ∩ g24LSet
  set FP := F ∩ g24PSet
  set FT := F ∩ g24TSet
  have hpart : FL.card + FP.card + FT.card + 1 = F.card := card_partition_of_mem_zero h0
  have hFT_le : FT.card ≤ 2 :=
    (Finset.card_le_card Finset.inter_subset_right).trans (by decide : g24TSet.card ≤ 2)
  have hsum : FL.card + FP.card + FT.card ≤ 4 := by omega
  -- Every line `a ∈ g24LSet` is either in `FL` or adjacent to some vertex in `FP ∪ FT`.
  have hLcov : g24LSet ⊆ FL ∪ FP.biUnion coverL ∪ FT.biUnion coverL := by
    intro a haL
    by_cases haF : a ∈ F
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨haF, haL⟩))
    · have ha0 : g24Graph.Adj a 0 := (by decide : ∀ w ∈ g24LSet, g24Graph.Adj w 0) a haL
      obtain ⟨z, hzF, hz0, haz⟩ := hF.exists_ne_adj haF h0 ha0
      rcases vertex_partition z with rfl | hzL | hzP | hzT
      · exact (hz0 rfl).elim
      · exact ((by decide : ∀ w ∈ g24LSet, ∀ u ∈ g24LSet, ¬ g24Graph.Adj w u) a haL z hzL haz).elim
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_inter.mpr ⟨hzF, hzP⟩,
          Finset.mem_filter.mpr ⟨haL, Or.inr haz⟩⟩
      · refine Finset.mem_union_right _ ?_
        exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_inter.mpr ⟨hzF, hzT⟩,
          Finset.mem_filter.mpr ⟨haL, Or.inr haz⟩⟩
  have hLcard : 12 ≤ FL.card + (FP.biUnion coverL).card + (FT.biUnion coverL).card := by
    have h1 : (12 : ℕ) = g24LSet.card := by decide
    rw [h1]
    exact (Finset.card_le_card hLcov).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hFT_cov : (FT.biUnion coverL).card ≤ 3 * FT.card := by
    have h1 := Finset.card_biUnion_le (s := FT) (t := coverL)
    have h2 : ∑ t ∈ FT, (coverL t).card ≤ ∑ _t ∈ FT, 3 :=
      Finset.sum_le_sum fun t ht ↦
        (by decide : ∀ w ∈ g24TSet, (coverL w).card ≤ 3) t (Finset.mem_inter.mp ht).2
    simpa [Finset.sum_const, mul_comm] using h1.trans h2
  have hFP_cov : (FP.biUnion coverL).card ≤ 4 * FP.card := by
    have h1 := Finset.card_biUnion_le (s := FP) (t := coverL)
    have h2 : ∑ p ∈ FP, (coverL p).card ≤ ∑ _p ∈ FP, 4 :=
      Finset.sum_le_sum fun p hp ↦
        (by decide : ∀ w ∈ g24PSet, (coverL w).card ≤ 4) p (Finset.mem_inter.mp hp).2
    simpa [Finset.sum_const, mul_comm] using h1.trans h2
  by_cases hp1 : FP.card ≤ 1
  · omega
  · have hp_cases : FP.card = 2 ∨ FP.card = 3 ∨ FP.card = 4 := by omega
    rcases hp_cases with hp2 | hp3 | hp4
    · obtain ⟨p1, p2, hp12, hFPeq⟩ := Finset.card_eq_two.mp hp2
      have hp1P : p1 ∈ g24PSet := (Finset.mem_inter.mp (hFPeq ▸ Finset.mem_insert_self p1 {p2})).2
      have hp2P : p2 ∈ g24PSet :=
        (Finset.mem_inter.mp (hFPeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p2))).2
      have hcov7 : (FP.biUnion coverL).card ≤ 7 := by
        rw [hFPeq, Finset.biUnion_insert, Finset.singleton_biUnion]
        exact (by decide : ∀ a ∈ g24PSet, ∀ b ∈ g24PSet, (coverL a ∪ coverL b).card ≤
          7) p1 hp1P p2 hp2P
      by_cases ht1 : FT.card ≤ 1
      · omega
      · have ht2 : FT.card = 2 := by omega
        have hFL0 : FL = ∅ := Finset.card_eq_zero.mp (by omega)
        have hFTeq : FT = g24TSet := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
          (by rw [ht2]; decide)
        have hsub' : g24LSet ⊆ coverL p1 ∪ coverL p2 ∪ coverL 22 ∪ coverL 23 := by
          intro a ha
          have ha' := hLcov ha
          rw [hFL0, hFPeq, hFTeq] at ha'
          simp only [Finset.empty_union, g24TSet, Finset.biUnion_insert, Finset.singleton_biUnion,
            Finset.union_assoc] at ha' ⊢
          exact ha'
        have hlt12 : (coverL p1 ∪ coverL p2 ∪ coverL 22 ∪ coverL 23).card < 12 :=
          (by decide : ∀ a ∈ g24PSet, ∀ b ∈ g24PSet,
            (coverL a ∪ coverL b ∪ coverL 22 ∪ coverL 23).card < 12) p1 hp1P p2 hp2P
        have hL12 : (12 : ℕ) = g24LSet.card := by decide
        have := Finset.card_le_card hsub'
        omega
    · by_cases ht0 : FT.card = 0
      · obtain ⟨p1, p2, p3, _, _, _, hFPeq⟩ := Finset.card_eq_three.mp hp3
        have hp1m : p1 ∈ FP := by rw [hFPeq]; simp
        have hp2m : p2 ∈ FP := by rw [hFPeq]; simp
        have hp3m : p3 ∈ FP := by rw [hFPeq]; simp
        have hp1P : p1 ∈ g24PSet := (Finset.mem_inter.mp hp1m).2
        have hp2P : p2 ∈ g24PSet := (Finset.mem_inter.mp hp2m).2
        have hp3P : p3 ∈ g24PSet := (Finset.mem_inter.mp hp3m).2
        have hcov10 : (FP.biUnion coverL).card ≤ 10 := by
          rw [hFPeq, Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion]
          exact (by decide : ∀ a ∈ g24PSet, ∀ b ∈ g24PSet, ∀ c ∈ g24PSet,
            (coverL a ∪ (coverL b ∪ coverL c)).card ≤ 10) p1 hp1P p2 hp2P p3 hp3P
        omega
      · -- `FP.card = 3`, `FT.card = 1`, `FL = ∅`: the other guard in `g24TSet \ FT` has
        -- unique neighbor `0`.
        have hFL0 : FL = ∅ := Finset.card_eq_zero.mp (by omega)
        have hlt : FT.card < g24TSet.card := by
          have : g24TSet.card = 2 := by decide
          omega
        obtain ⟨t', ht'T, ht'FT⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        have ht'F : t' ∉ F := fun h ↦ ht'FT (Finset.mem_inter.mpr ⟨h, ht'T⟩)
        refine not_isFort_of_unique_nbr ht'F h0
          ((by decide : ∀ w ∈ g24TSet, g24Graph.Adj w 0) t' ht'T) ?_ hF
        intro z hzF ht'z
        rcases vertex_partition z with rfl | hzL | hzP | hzT
        · rfl
        · have : z ∈ FL := Finset.mem_inter.mpr ⟨hzF, hzL⟩
          rw [hFL0] at this
          exact (Finset.notMem_empty z this).elim
        · exact ((by decide : ∀ w ∈ g24TSet, ∀ u ∈ g24PSet,
          ¬ g24Graph.Adj w u) t' ht'T z hzP ht'z).elim
        · exact ((by decide : ∀ w ∈ g24TSet, ∀ u ∈ g24TSet,
          ¬ g24Graph.Adj w u) t' ht'T z hzT ht'z).elim
    · -- `FP.card = 4`, so `FL = ∅` and `FT = ∅`, hence `22 ∉ F` has unique neighbor `0`!
      have hFL0 : FL = ∅ := Finset.card_eq_zero.mp (by omega)
      have hFT0 : FT = ∅ := Finset.card_eq_zero.mp (by omega)
      have h22F : (22 : Fin 24) ∉ F := fun h ↦ by
        have : (22 : Fin 24) ∈ FT := Finset.mem_inter.mpr ⟨h, by decide⟩
        rw [hFT0] at this
        exact Finset.notMem_empty 22 this
      refine not_isFort_of_unique_nbr h22F h0 (by decide) ?_ hF
      intro z hzF h22z
      rcases vertex_partition z with rfl | hzL | hzP | hzT
      · rfl
      · have : z ∈ FL := Finset.mem_inter.mpr ⟨hzF, hzL⟩
        rw [hFL0] at this
        exact (Finset.notMem_empty z this).elim
      · exact ((by decide : ∀ u ∈ g24PSet, ¬ g24Graph.Adj 22 u) z hzP h22z).elim
      · exact ((by decide : ∀ u ∈ g24TSet, ¬ g24Graph.Adj 22 u) z hzT h22z).elim

/-- Depth-9 check: no nonempty subset `F ⊆ g24PSet` of size `≤ 5` is a fort of `g24Graph`. -/
private def checkNoFortInP : Bool :=
  g24ForAllSubsetsLe 9 5 0 (fun m ↦ m == 0 || !g24IsFortMask (m <<< 13))

private lemma checkNoFortInP_true : checkNoFortInP = true := by
  decide

/-- Depth-12 check: no nonempty subset `F ⊆ g24LSet` of size `≤ 5` is a fort of `g24Graph`. -/
private def checkNoFortInL : Bool :=
  g24ForAllSubsetsLe 12 5 0 (fun m ↦ m == 0 || !g24IsFortMask (m <<< 1))

private lemma checkNoFortInL_true : checkNoFortInL = true := by
  decide

private lemma isFortMask_eq_true_of_isFort {F : Finset (Fin 24)} {M : ℕ}
    (hF : IsFort g24Graph (F : Set (Fin 24)))
    (hbit : ∀ v : Fin 24, M.testBit v.val = decide (v ∈ F)) :
    g24IsFortMask M = true := by
  simp only [g24IsFortMask, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · obtain ⟨v, hv⟩ := hF.nonempty
    exact ⟨v, List.mem_finRange v, by rw [hbit v]; exact decide_eq_true hv⟩
  · intro x _
    by_cases hxF : x ∈ F
    · exact Or.inl (by rw [hbit x]; exact decide_eq_true hxF)
    · right
      intro h1
      set l := (g24AdjList x).filter (fun y ↦ M.testBit y.val)
      have hlen1 : l.length = 1 := by
        simpa [l, g24NbrCount, List.countP_eq_length_filter] using h1
      obtain ⟨y, hl_eq⟩ := List.length_eq_one_iff.mp hlen1
      have hyl : y ∈ l := by rw [hl_eq]; exact List.mem_cons_self
      have hy_filt := List.mem_filter.mp hyl
      have hyF : y ∈ F := of_decide_eq_true (hbit y ▸ hy_filt.2)
      have hxy : g24Graph.Adj x y := (g24Graph_adj_iff_mem_adjList x y).mpr hy_filt.1
      obtain ⟨z, hzF, hzy, hxz⟩ := hF.exists_ne_adj hxF hyF hxy
      have hzl : z ∈ l := List.mem_filter.mpr
        ⟨(g24Graph_adj_iff_mem_adjList x z).mp hxz, by rw [hbit z]; exact decide_eq_true hzF⟩
      rw [hl_eq, List.mem_singleton] at hzl
      exact hzy hzl

private lemma subCount_le_card_of_offset (F : Finset (Fin 24)) (off k : ℕ)
    (hoff : off + k ≤ 24) :
    g24SubCount (fun i ↦ if h : off + i < 24 then decide ((⟨off +
      i, h⟩ : Fin 24) ∈ F) else false) k ≤
      F.card := by
  have hsub : ∀ m, m ≤ k →
      g24SubCount (fun i ↦ if h : off + i < 24 then decide ((⟨off +
        i, h⟩ : Fin 24) ∈ F) else false) m =
        (F.filter (fun v : Fin 24 ↦ off ≤ v.val ∧ v.val < off + m)).card := by
    intro m hm
    induction m with
    | zero =>
      simp only [g24SubCount, Nat.add_zero]
      exact (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun v _ ↦ by omega)).symm
    | succ r ih =>
      have hr : r ≤ k := by omega
      have hlt24 : off + r < 24 := by omega
      let vr : Fin 24 := ⟨off + r, hlt24⟩
      have hsplit : F.filter (fun v : Fin 24 ↦ off ≤ v.val ∧ v.val < off + (r + 1)) =
          (if vr ∈ F then {vr} else ∅) ∪
            F.filter (fun v : Fin 24 ↦ off ≤ v.val ∧ v.val < off + r) := by
        ext v
        by_cases hvr : vr ∈ F
        · simp only [hvr, ↓reduceIte, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter]
          constructor
          · rintro ⟨hvF, h1, h2⟩
            by_cases heq : v.val = off + r
            · left; exact Fin.ext heq
            · right; exact ⟨hvF, h1, by omega⟩
          · rintro (rfl | ⟨hvF, h1, h2⟩)
            · exact ⟨hvr, by dsimp [vr]; omega, by dsimp [vr]; omega⟩
            · exact ⟨hvF, h1, by omega⟩
        · simp only [hvr, ↓reduceIte, Finset.empty_union, Finset.mem_filter]
          constructor
          · rintro ⟨hvF, h1, h2⟩
            refine ⟨hvF, h1, ?_⟩
            by_contra hge
            have : v = vr := Fin.ext (by dsimp [vr]; omega)
            exact hvr (this ▸ hvF)
          · rintro ⟨hvF, h1, h2⟩
            exact ⟨hvF, h1, by omega⟩
      have hdisj : Disjoint (if vr ∈ F then ({vr} : Finset (Fin 24)) else ∅)
          (F.filter (fun v : Fin 24 ↦ off ≤ v.val ∧ v.val < off + r)) := by
        split_ifs
        · exact Finset.disjoint_singleton_left.mpr fun h ↦ by
            have := (Finset.mem_filter.mp h).2.2
            dsimp [vr] at this
            omega
        · exact Finset.disjoint_empty_left _
      rw [hsplit, Finset.card_union_of_disjoint hdisj, ← ih hr]
      simp only [g24SubCount, hlt24, ↓reduceDIte]
      by_cases hvr : vr ∈ F <;> simp [hvr, vr]
  rw [hsub k le_rfl]
  exact Finset.card_le_card (Finset.filter_subset _ F)

/-- No nonempty subset of `g24PSet` of size `≤ 5` is a fort of `g24Graph`. -/
private lemma no_small_fort_subset_P {F : Finset (Fin 24)} (hne : F.Nonempty) (hcard : F.card ≤ 5)
    (hsub : F ⊆ g24PSet) : ¬ IsFort g24Graph (F : Set (Fin 24)) := by
  intro hF
  let f : ℕ → Bool := fun i ↦ if h : 13 + i < 24 then decide ((⟨13 + i, h⟩ : Fin 24) ∈ F) else false
  have hc : g24SubCount f 9 ≤ 5 := (subCount_le_card_of_offset F 13 9 (by omega)).trans hcard
  have hcheck := forAllSubsetsLe_subMask f checkNoFortInP_true hc
  simp only [Nat.zero_or, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcheck
  have hbit : ∀ v : Fin 24, (g24SubMask f 9 <<< 13).testBit v.val = decide (v ∈ F) := by
    intro v
    rw [Nat.testBit_shiftLeft]
    by_cases hge : 13 ≤ v.val
    · rw [decide_eq_true hge, Bool.true_and, testBit_subMask]
      by_cases hlt : v.val - 13 < 9
      · have hlt24 : 13 + (v.val - 13) < 24 := by omega
        have heq : (⟨13 + (v.val - 13), hlt24⟩ : Fin 24) = v := Fin.ext (by dsimp; omega)
        simp [f, hlt, hlt24, heq]
      · have hvP : v ∉ g24PSet := by
          have : ∀ w : Fin 24, 13 ≤ w.val → ¬ w.val - 13 < 9 → w ∉ g24PSet := by decide
          exact this v hge hlt
        have hvF : v ∉ F := fun h ↦ hvP (hsub h)
        simp [hlt, hvF]
    · have hvP : v ∉ g24PSet := by
        have : ∀ w : Fin 24, ¬ 13 ≤ w.val → w ∉ g24PSet := by decide
        exact this v hge
      have hvF : v ∉ F := fun h ↦ hvP (hsub h)
      simp [hge, hvF]
  rcases hcheck with hzero | hnotfort
  · obtain ⟨v, hvF⟩ := hne
    have hvbit := hbit v
    rw [hzero, Nat.zero_shiftLeft, Nat.zero_testBit, decide_eq_true hvF] at hvbit
    exact Bool.false_ne_true hvbit
  · have := isFortMask_eq_true_of_isFort hF hbit
    rw [hnotfort] at this
    exact Bool.false_ne_true this

/-- No nonempty subset of `g24LSet` of size `≤ 5` is a fort of `g24Graph`. -/
private lemma no_small_fort_subset_L {F : Finset (Fin 24)} (hne : F.Nonempty) (hcard : F.card ≤ 5)
    (hsub : F ⊆ g24LSet) : ¬ IsFort g24Graph (F : Set (Fin 24)) := by
  intro hF
  let f : ℕ → Bool := fun i ↦ if h : 1 + i < 24 then decide ((⟨1 + i, h⟩ : Fin 24) ∈ F) else false
  have hc : g24SubCount f 12 ≤ 5 := (subCount_le_card_of_offset F 1 12 (by omega)).trans hcard
  have hcheck := forAllSubsetsLe_subMask f checkNoFortInL_true hc
  simp only [Nat.zero_or, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcheck
  have hbit : ∀ v : Fin 24, (g24SubMask f 12 <<< 1).testBit v.val = decide (v ∈ F) := by
    intro v
    rw [Nat.testBit_shiftLeft]
    by_cases hge : 1 ≤ v.val
    · rw [decide_eq_true hge, Bool.true_and, testBit_subMask]
      by_cases hlt : v.val - 1 < 12
      · have hlt24 : 1 + (v.val - 1) < 24 := by omega
        have heq : (⟨1 + (v.val - 1), hlt24⟩ : Fin 24) = v := Fin.ext (by dsimp; omega)
        simp [f, hlt, hlt24, heq]
      · have hvL : v ∉ g24LSet := by
          have : ∀ w : Fin 24, 1 ≤ w.val → ¬ w.val - 1 < 12 → w ∉ g24LSet := by decide
          exact this v hge hlt
        have hvF : v ∉ F := fun h ↦ hvL (hsub h)
        simp [hlt, hvF]
    · have hvL : v ∉ g24LSet := by
        have : ∀ w : Fin 24, ¬ 1 ≤ w.val → w ∉ g24LSet := by decide
        exact this v hge
      have hvF : v ∉ F := fun h ↦ hvL (hsub h)
      simp [hge, hvF]
  rcases hcheck with hzero | hnotfort
  · obtain ⟨v, hvF⟩ := hne
    have hvbit := hbit v
    rw [hzero, Nat.zero_shiftLeft, Nat.zero_testBit, decide_eq_true hvF] at hvbit
    exact Bool.false_ne_true hvbit
  · have := isFortMask_eq_true_of_isFort hF hbit
    rw [hnotfort] at this
    exact Bool.false_ne_true this

/-- Helper for symmetric-difference elimination when `FL = {a₁, a₂}` (`a₁ ≠ a₂`)
and `FP.card ≤ 3`. -/
private lemma no_fort_of_two_lines {F : Finset (Fin 24)} {a1 a2 : Fin 24}
    (ha1L : a1 ∈ g24LSet) (ha2L : a2 ∈ g24LSet) (hneq : a1 ≠ a2)
    (hFL : F ∩ g24LSet = {a1, a2}) (hFP : (F ∩ g24PSet).card ≤ 3) :
    ¬ IsFort g24Graph (F : Set (Fin 24)) := by
  intro hF
  set S := g24PSet.filter (fun r ↦ decide (g24Graph.Adj a1 r) ≠ decide (g24Graph.Adj a2 r))
  have hS4 : 4 ≤ S.card :=
    (by decide : ∀ x ∈ g24LSet, ∀ y ∈ g24LSet, x ≠ y →
      4 ≤ (g24PSet.filter (fun r ↦ decide (g24Graph.Adj x r) ≠ decide (g24Graph.Adj y r))).card)
      a1 ha1L a2 ha2L hneq
  have hlt : (F ∩ g24PSet).card < S.card := by omega
  obtain ⟨r, hrS, hrFP⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hrP : r ∈ g24PSet := (Finset.mem_filter.mp hrS).1
  have hrDiff : decide (g24Graph.Adj a1 r) ≠ decide (g24Graph.Adj a2 r) :=
    (Finset.mem_filter.mp hrS).2
  have hrF : r ∉ F := fun h ↦ hrFP (Finset.mem_inter.mpr ⟨h, hrP⟩)
  have hP_nbr_L : ∀ z : Fin 24, g24Graph.Adj r z → z ∈ g24LSet :=
    (by decide : ∀ u ∈ g24PSet, ∀ z : Fin 24, g24Graph.Adj u z → z ∈ g24LSet) r hrP
  by_cases h1 : g24Graph.Adj a1 r
  · have h2 : ¬ g24Graph.Adj a2 r := by
      intro h2
      exact hrDiff (by simp [h1, h2])
    have ha1F : a1 ∈ F := (Finset.mem_inter.mp (hFL ▸ Finset.mem_insert_self a1 {a2})).1
    refine not_isFort_of_unique_nbr hrF ha1F h1.symm ?_ hF
    intro z hzF hrz
    have hzFL : z ∈ F ∩ g24LSet := Finset.mem_inter.mpr ⟨hzF, hP_nbr_L z hrz⟩
    rw [hFL, Finset.mem_insert, Finset.mem_singleton] at hzFL
    rcases hzFL with rfl | rfl
    · rfl
    · exact (h2 hrz.symm).elim
  · have h2 : g24Graph.Adj a2 r := by
      by_contra h2
      exact hrDiff (by simp [h1, h2])
    have ha2F : a2 ∈ F :=
      (Finset.mem_inter.mp (hFL ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a2))).1
    refine not_isFort_of_unique_nbr hrF ha2F h2.symm ?_ hF
    intro z hzF hrz
    have hzFL : z ∈ F ∩ g24LSet := Finset.mem_inter.mpr ⟨hzF, hP_nbr_L z hrz⟩
    rw [hFL, Finset.mem_insert, Finset.mem_singleton] at hzFL
    rcases hzFL with rfl | rfl
    · exact (h1 hrz.symm).elim
    · rfl

/-- Helper: when `0 ∉ F`, `F ∩ g24PSet = ∅`, `F.card ≤ 5`, neither guard `22` nor `23`
can lie in `F`. -/
private lemma guard_not_mem_of_FP_empty {F : Finset (Fin 24)} (hcard : F.card ≤ 5)
    (h0 : (0 : Fin 24) ∉ F) (hFP0 : F ∩ g24PSet = ∅) (hF : IsFort g24Graph (F : Set (Fin 24))) :
    (22 : Fin 24) ∉ F ∧ (23 : Fin 24) ∉ F := by
  have hguard : ∀ (t : Fin 24) (C : Finset (Fin 24)),
      t ∈ g24TSet → C ⊆ g24LSet → C.card = 3 →
      (∀ a ∈ C, g24Graph.Adj a t ∧ ∀ z : Fin 24, g24Graph.Adj a z → z = 0 ∨ z ∈ g24PSet ∨ z = t) →
      (∀ p ∈ g24PSet, (C.filter (g24Graph.Adj p)).card = 1) →
      t ∉ F := by
    intro t C _ hCL hC3 hCnbr hCpart htF
    -- Every `a ∈ C` must lie in `F` (otherwise its unique neighbor in `F` is `t`).
    have hCF : C ⊆ F := by
      intro a haC
      by_contra haF
      refine not_isFort_of_unique_nbr haF htF (hCnbr a haC).1 ?_ hF
      intro z hzF haz
      rcases (hCnbr a haC).2 z haz with rfl | hzP | rfl
      · exact (h0 hzF).elim
      · have : z ∈ F ∩ g24PSet := Finset.mem_inter.mpr ⟨hzF, hzP⟩
        rw [hFP0] at this
        exact (Finset.notMem_empty z this).elim
      · rfl
    -- `insert t C ⊆ F` has size `4`, so `((F ∩ g24LSet) \ C).card ≤ 1`.
    have htnotC : t ∉ C := fun h ↦
      (by decide : ∀ w ∈ g24TSet, w ∉ g24LSet) t (‹t ∈ g24TSet›) (hCL h)
    have h4 : (insert t C).card = 4 := by rw [Finset.card_insert_of_notMem htnotC, hC3]
    have hsub4 : insert t C ⊆ F := Finset.insert_subset htF hCF
    have hFL_diff : ((F ∩ g24LSet) \ C).card ≤ 1 := by
      have hsubD : (F ∩ g24LSet) \ C ⊆ F \ insert t C := by
        intro v hv
        rw [Finset.mem_sdiff] at hv ⊢
        refine ⟨(Finset.mem_inter.mp hv.1).1, fun hv' ↦ ?_⟩
        rcases Finset.mem_insert.mp hv' with rfl | hvC
        · exact (by decide : ∀ w ∈ g24TSet,
          w ∉ g24LSet) v ‹v ∈ g24TSet› (Finset.mem_inter.mp hv.1).2
        · exact hv.2 hvC
      have hcd := Finset.card_le_card hsubD
      rw [Finset.card_sdiff_of_subset hsub4, h4] at hcd
      omega
    -- Any single extra line in `(F ∩ g24LSet) \ C` hits at most 3 points of `g24PSet`; 3 < 9 =
    -- g24PSet.card!
    set hitP := ((F ∩ g24LSet) \ C).biUnion (fun a ↦ g24PSet.filter (g24Graph.Adj a))
    have hhit_le : hitP.card ≤ 3 := by
      have h1 := Finset.card_biUnion_le (s := (F ∩ g24LSet) \ C) (t :=
        fun a ↦ g24PSet.filter (g24Graph.Adj a))
      have h2 : ∑ a ∈ (F ∩ g24LSet) \ C, (g24PSet.filter (g24Graph.Adj a)).card ≤
          ∑ _a ∈ (F ∩ g24LSet) \ C, 3 :=
        Finset.sum_le_sum fun a ha ↦
          (by decide : ∀ w ∈ g24LSet, (g24PSet.filter (g24Graph.Adj w)).card ≤ 3) a
            (Finset.mem_inter.mp (Finset.mem_sdiff.mp ha).1).2
      have h3 : hitP.card ≤ ((F ∩ g24LSet) \ C).card * 3 := by
        simpa [Finset.sum_const] using h1.trans h2
      omega
    have hlt9 : hitP.card < g24PSet.card := by
      have : g24PSet.card = 9 := by decide
      omega
    obtain ⟨p, hpP, hphit⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt9
    have hpF : p ∉ F := fun h ↦ by
      have : p ∈ F ∩ g24PSet := Finset.mem_inter.mpr ⟨h, hpP⟩
      rw [hFP0] at this
      exact Finset.notMem_empty p this
    obtain ⟨a, haEq⟩ := Finset.card_eq_one.mp (hCpart p hpP)
    have haMem : a ∈ C.filter (g24Graph.Adj p) := haEq ▸ Finset.mem_singleton_self a
    have haC : a ∈ C := (Finset.mem_filter.mp haMem).1
    have hpa : g24Graph.Adj p a := (Finset.mem_filter.mp haMem).2
    refine not_isFort_of_unique_nbr hpF (hCF haC) hpa ?_ hF
    intro z hzF hpz
    have hzL : z ∈ g24LSet :=
      (by decide : ∀ u ∈ g24PSet, ∀ w : Fin 24, g24Graph.Adj u w → w ∈ g24LSet) p hpP z hpz
    by_cases hzC : z ∈ C
    · have hzMem : z ∈ C.filter (g24Graph.Adj p) := Finset.mem_filter.mpr ⟨hzC, hpz⟩
      rw [haEq, Finset.mem_singleton] at hzMem
      exact hzMem
    · exfalso
      exact hphit (Finset.mem_biUnion.mpr ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hzF, hzL⟩,
        hzC⟩,
        Finset.mem_filter.mpr ⟨hpP, hpz.symm⟩⟩)
  constructor
  · exact hguard 22 {1, 2, 3} (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hguard 23 {4, 5, 6} (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Helper: lines in `{7..12}` adjacent to a point `q ∈ g24PSet` (always exactly 2 lines). -/
private def unguardedLines (q : Fin 24) : Finset (Fin 24) :=
  ({7, 8, 9, 10, 11, 12} : Finset (Fin 24)).filter (g24Graph.Adj q)

private def unguardedMask (q : Fin 24) : ℕ :=
  g24AdjMask q &&& 8064

private lemma testBit_one_shiftLeft_fin (a u : Fin 24) :
    (1 <<< a.val).testBit u.val = decide (u = a) := by
  decide +revert

private lemma testBit_unguardedMask (q : Fin 24) (hq : q ∈ g24PSet) (u : Fin 24) :
    (unguardedMask q).testBit u.val = decide (u ∈ unguardedLines q) := by
  exact (by decide : ∀ w ∈ g24PSet, ∀ x : Fin 24,
    (unguardedMask w).testBit x.val = decide (x ∈ unguardedLines w)) q hq u

private lemma testBit_linePtsMask (a : Fin 24) (ha : a ∈ g24LSet) (u : Fin 24) :
    (g24AdjMask a &&& 4186112).testBit u.val = decide (u ∈ g24PSet.filter (g24Graph.Adj a)) := by
  exact (by decide : ∀ w ∈ g24LSet, ∀ x : Fin 24,
    (g24AdjMask w &&& 4186112).testBit x.val = decide (x ∈ g24PSet.filter (g24Graph.Adj w))) a ha u

/-- **Case 2 (`0 ∉ F`)**: no nonempty fort of `g24Graph` avoiding `0` has cardinality `≤ 5`. -/
private lemma no_small_fort_zero_notMem {F : Finset (Fin 24)} (hne : F.Nonempty)
    (hcard : F.card ≤ 5) (h0 : (0 : Fin 24) ∉ F) : ¬ IsFort g24Graph (F : Set (Fin 24)) := by
  intro hF
  set FL := F ∩ g24LSet
  set FP := F ∩ g24PSet
  set FT := F ∩ g24TSet
  have hpart : FL.card + FP.card + FT.card = F.card := card_partition_of_not_mem_zero h0
  have hFT_le : FT.card ≤ 2 :=
    (Finset.card_le_card Finset.inter_subset_right).trans (by decide : g24TSet.card ≤ 2)
  -- Since `0 ∉ F` and `N(0) = g24LSet ∪ g24TSet`, `FL.card + FT.card ≠ 1`.
  have hLT_ne1 : FL.card + FT.card ≠ 1 := by
    intro h1
    have hdisj : Disjoint FL FT :=
      Finset.disjoint_left.mpr fun v hL hT ↦
        (by decide : ∀ w : Fin 24, w ∈ g24LSet → w ∉ g24TSet) v (Finset.mem_inter.mp hL).2
          (Finset.mem_inter.mp hT).2
    have hcardU : (FL ∪ FT).card = 1 := by
      rw [Finset.card_union_of_disjoint hdisj, h1]
    obtain ⟨y, hyEq⟩ := Finset.card_eq_one.mp hcardU
    have hyMem : y ∈ FL ∪ FT := hyEq ▸ Finset.mem_singleton_self y
    have hyF : y ∈ F := by
      rcases Finset.mem_union.mp hyMem with h | h <;> exact (Finset.mem_inter.mp h).1
    have h0y : g24Graph.Adj 0 y := by
      rcases Finset.mem_union.mp hyMem with h | h
      · exact (by decide : ∀ w ∈ g24LSet, g24Graph.Adj 0 w) y (Finset.mem_inter.mp h).2
      · exact (by decide : ∀ w ∈ g24TSet, g24Graph.Adj 0 w) y (Finset.mem_inter.mp h).2
    refine not_isFort_of_unique_nbr h0 hyF h0y ?_ hF
    intro z hzF h0z
    have hzU : z ∈ FL ∪ FT := by
      rcases vertex_partition z with rfl | hzL | hzP | hzT
      · exact (g24Graph.loopless.irrefl 0 h0z).elim
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hzF, hzL⟩)
      · exact ((by decide : ∀ w ∈ g24PSet, ¬ g24Graph.Adj 0 w) z hzP h0z).elim
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hzF, hzT⟩)
    rw [hyEq, Finset.mem_singleton] at hzU
    exact hzU
  -- Split on `FL.card + FT.card = 0` (`F ⊆ g24PSet`) vs `2 ≤ FL.card + FT.card`.
  by_cases hLT0 : FL.card + FT.card = 0
  · have hFL0 : FL = ∅ := Finset.card_eq_zero.mp (by omega)
    have hFT0 : FT = ∅ := Finset.card_eq_zero.mp (by omega)
    have hsubP : F ⊆ g24PSet := by
      intro v hv
      rcases vertex_partition v with rfl | hvL | hvP | hvT
      · exact (h0 hv).elim
      · have : v ∈ FL := Finset.mem_inter.mpr ⟨hv, hvL⟩
        rw [hFL0] at this; exact (Finset.notMem_empty v this).elim
      · exact hvP
      · have : v ∈ FT := Finset.mem_inter.mpr ⟨hv, hvT⟩
        rw [hFT0] at this; exact (Finset.notMem_empty v this).elim
    exact no_small_fort_subset_P hne hcard hsubP hF
  · have hLT2 : 2 ≤ FL.card + FT.card := by omega
    have hFP_le3 : FP.card ≤ 3 := by omega
    interval_cases hp : FP.card
    · -- Subcase `p = 0`: `FP = ∅`, so guards `22, 23 ∉ F`, hence `F ⊆ g24LSet`.
      have hFP0 : FP = ∅ := Finset.card_eq_zero.mp hp
      have ⟨h22, h23⟩ := guard_not_mem_of_FP_empty hcard h0 hFP0 hF
      have hsubL : F ⊆ g24LSet := by
        intro v hv
        rcases vertex_partition v with rfl | hvL | hvP | hvT
        · exact (h0 hv).elim
        · exact hvL
        · have : v ∈ FP := Finset.mem_inter.mpr ⟨hv, hvP⟩
          rw [hFP0] at this; exact (Finset.notMem_empty v this).elim
        · have : v = 22 ∨ v = 23 := by simpa [g24TSet] using hvT
          rcases this with rfl | rfl
          · exact (h22 hv).elim
          · exact (h23 hv).elim
      exact no_small_fort_subset_L hne hcard hsubL hF
    · -- Subcase `p = 1`: `FP = {q}`. Both unguarded lines `a₁, a₂ ∈ {7..12}` through `q`
      -- lie in `F`,
      -- forcing 2 more lines `b₁, b₂ ∈ FL` and `FT = ∅`, checked on `9 × 12 × 12` triples.
      obtain ⟨q, hFPq⟩ := Finset.card_eq_one.mp hp
      have hqMem : q ∈ FP := hFPq ▸ Finset.mem_singleton_self q
      have hqF : q ∈ F := (Finset.mem_inter.mp hqMem).1
      have hqP : q ∈ g24PSet := (Finset.mem_inter.mp hqMem).2
      have hUsubF : unguardedLines q ⊆ FL := by
        intro a haU
        have ha712 : a ∈ ({7, 8, 9, 10, 11, 12} : Finset (Fin 24)) := (Finset.mem_filter.mp haU).1
        have hqa : g24Graph.Adj q a := (Finset.mem_filter.mp haU).2
        have haL : a ∈ g24LSet :=
          (by decide : ({7, 8, 9, 10, 11, 12} : Finset (Fin 24)) ⊆ g24LSet) ha712
        refine Finset.mem_inter.mpr ⟨?_, haL⟩
        by_contra haF
        refine not_isFort_of_unique_nbr haF hqF hqa.symm ?_ hF
        intro z hzF haz
        rcases vertex_partition z with rfl | hzL | hzP | hzT
        · exact (h0 hzF).elim
        · exact ((by decide : ∀ w ∈ g24LSet, ∀ u ∈ g24LSet,
          ¬ g24Graph.Adj w u) a haL z hzL haz).elim
        · have hzFP : z ∈ FP := Finset.mem_inter.mpr ⟨hzF, hzP⟩
          rw [hFPq, Finset.mem_singleton] at hzFP
          exact hzFP
        · exact ((by decide : ∀ w ∈ ({7, 8, 9, 10, 11, 12} : Finset (Fin 24)),
            ∀ u ∈ g24TSet, ¬ g24Graph.Adj w u) a ha712 z hzT haz).elim
      have hUcard : (unguardedLines q).card = 2 :=
        (by decide : ∀ w ∈ g24PSet, (unguardedLines w).card = 2) q hqP
      -- Every point `r ∈ g24PSet \ {q}` adjacent to `unguardedLines q` (4 points!) needs a neighbor
      -- in `FL \ unguardedLines q`.
      set Q := ((unguardedLines q).biUnion (fun a ↦ g24PSet.filter (g24Graph.Adj a))).erase q
      have hQ4 : Q.card = 4 :=
        (by decide : ∀ w ∈ g24PSet,
          (((unguardedLines w).biUnion (fun a ↦ g24PSet.filter (g24Graph.Adj a))).erase w).card =
            4) q hqP
      have hQcov : Q ⊆ (FL \ unguardedLines q).biUnion (fun b ↦ g24PSet.filter (g24Graph.Adj b))
        := by
        intro r hrQ
        have hrne : r ≠ q := (Finset.mem_erase.mp hrQ).1
        have hrU := Finset.mem_biUnion.mp (Finset.mem_erase.mp hrQ).2
        rcases hrU with ⟨a, haU, hra⟩
        have hrP : r ∈ g24PSet := (Finset.mem_filter.mp hra).1
        have har : g24Graph.Adj a r := (Finset.mem_filter.mp hra).2
        have hrF : r ∉ F := fun h ↦ by
          have : r ∈ FP := Finset.mem_inter.mpr ⟨h, hrP⟩
          rw [hFPq, Finset.mem_singleton] at this
          exact hrne this
        have haF : a ∈ F := (Finset.mem_inter.mp (hUsubF haU)).1
        obtain ⟨b, hbF, hba, hrb⟩ := hF.exists_ne_adj hrF haF har.symm
        have hbL : b ∈ g24LSet :=
          (by decide : ∀ u ∈ g24PSet, ∀ w : Fin 24, g24Graph.Adj u w → w ∈ g24LSet) r hrP b hrb
        have hbU : b ∉ unguardedLines q := by
          intro hbU
          have hdisj : ∀ w ∈ g24PSet, ∀ x ∈ unguardedLines w, ∀ y ∈ unguardedLines w,
              x ≠ y → ∀ u ∈ g24PSet, u ≠ w → ¬ (g24Graph.Adj x u ∧ g24Graph.Adj y u) := by decide
          exact hdisj q hqP a haU b hbU hba.symm r hrP hrne ⟨har, hrb.symm⟩
        exact Finset.mem_biUnion.mpr
          ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hbF, hbL⟩, hbU⟩,
            Finset.mem_filter.mpr ⟨hrP, hrb.symm⟩⟩
      have hdiff_ge2 : 2 ≤ (FL \ unguardedLines q).card := by
        have h1 := (Finset.card_le_card hQcov).trans
          (Finset.card_biUnion_le (s := FL \ unguardedLines q) (t :=
            fun b ↦ g24PSet.filter (g24Graph.Adj b)))
        have h2 : ∑ b ∈ FL \ unguardedLines q, (g24PSet.filter (g24Graph.Adj b)).card ≤
            ∑ _b ∈ FL \ unguardedLines q, 3 :=
          Finset.sum_le_sum fun b hb ↦
            (by decide : ∀ w ∈ g24LSet, (g24PSet.filter (g24Graph.Adj w)).card ≤ 3) b
              (Finset.mem_inter.mp (Finset.mem_sdiff.mp hb).1).2
        have h3 : Q.card ≤ (FL \ unguardedLines q).card * 3 := by
          simpa [Finset.sum_const] using h1.trans h2
        omega
      have hFL_ge4 : 4 ≤ FL.card := by
        have := Finset.card_sdiff_of_subset hUsubF
        omega
      have hFT0 : FT = ∅ := Finset.card_eq_zero.mp (by omega)
      have hdiff2 : (FL \ unguardedLines q).card = 2 := by
        have := Finset.card_sdiff_of_subset hUsubF
        omega
      obtain ⟨b1, b2, _, hdiffEq⟩ := Finset.card_eq_two.mp hdiff2
      have hb1L : b1 ∈ g24LSet :=
        (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hdiffEq ▸ Finset.mem_insert_self b1 {b2})).1).2
      have hb2L : b2 ∈ g24LSet :=
        (Finset.mem_inter.mp (Finset.mem_sdiff.mp
          (hdiffEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b2))).1).2
      have hFeq : F = insert q (unguardedLines q ∪ {b1, b2}) := by
        ext v
        constructor
        · intro hv
          rcases vertex_partition v with rfl | hvL | hvP | hvT
          · exact (h0 hv).elim
          · refine Finset.mem_insert_of_mem ?_
            by_cases hvU : v ∈ unguardedLines q
            · exact Finset.mem_union_left _ hvU
            · have : v ∈ FL \ unguardedLines q :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hv, hvL⟩, hvU⟩
              rw [hdiffEq] at this
              exact Finset.mem_union_right _ this
          · have : v ∈ FP := Finset.mem_inter.mpr ⟨hv, hvP⟩
            rw [hFPq, Finset.mem_singleton] at this
            rw [this]; exact Finset.mem_insert_self _ _
          · have : v ∈ FT := Finset.mem_inter.mpr ⟨hv, hvT⟩
            rw [hFT0] at this; exact (Finset.notMem_empty v this).elim
        · intro hv
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact hqF
          · rcases Finset.mem_union.mp hv' with hvU | hvB
            · exact (Finset.mem_inter.mp (hUsubF hvU)).1
            · rw [← hdiffEq] at hvB
              exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp hvB).1).1
      -- Build the 5-vertex bitmask and refute via `9 × 12 × 12` kernel check!
      let M := (1 <<< q.val) ||| (1 <<< b1.val) ||| (1 <<< b2.val) ||| unguardedMask q
      have hnot : ∀ w ∈ g24PSet, ∀ x ∈ g24LSet, ∀ y ∈ g24LSet,
          g24IsFortMask ((1 <<< w.val) ||| (1 <<< x.val) ||| (1 <<< y.val) ||| unguardedMask w) =
            false := by decide
      have hbit : ∀ v : Fin 24, M.testBit v.val = decide (v ∈ F) := by
        intro v
        rw [hFeq]
        simp only [M, Nat.testBit_or, testBit_one_shiftLeft_fin, testBit_unguardedMask q hqP v,
          Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
        by_cases h1 : v = q <;> by_cases h2 : v = b1 <;> by_cases h3 : v = b2 <;>
          by_cases h4 : v ∈ unguardedLines q <;> simp [h1, h2, h3, h4]
      have htrue := isFortMask_eq_true_of_isFort hF hbit
      rw [hnot q hqP b1 hb1L b2 hb2L] at htrue
      exact Bool.false_ne_true htrue
    · -- Subcase `p = 2`: `FP = {q₁, q₂}`, split on `FL.card ∈ {0, 1, 2, 3}`.
      obtain ⟨q1, q2, hq12, hFPeq⟩ := Finset.card_eq_two.mp hp
      have hq1m : q1 ∈ FP := by rw [hFPeq]; simp
      have hq2m : q2 ∈ FP := by rw [hFPeq]; simp
      have hq1P : q1 ∈ g24PSet := (Finset.mem_inter.mp hq1m).2
      have hq2P : q2 ∈ g24PSet := (Finset.mem_inter.mp hq2m).2
      have hq1F : q1 ∈ F := (Finset.mem_inter.mp hq1m).1
      have hq2F : q2 ∈ F := (Finset.mem_inter.mp hq2m).1
      have hFL_le3 : FL.card ≤ 3 := by omega
      interval_cases hl : FL.card
      · -- `l = 0, t = 2`: `F = {q₁, q₂, 22, 23}` (`9 × 9 = 81` checks).
        have hFL0 : FL = ∅ := Finset.card_eq_zero.mp hl
        have hFT2 : FT = g24TSet := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
          (by rw [(by decide : g24TSet.card = 2)]; omega)
        have hFeq : F = {q1, q2, 22, 23} := by
          ext v
          constructor
          · intro hv
            rcases vertex_partition v with rfl | hvL | hvP | hvT
            · exact (h0 hv).elim
            · have : v ∈ FL := Finset.mem_inter.mpr ⟨hv, hvL⟩
              rw [hFL0] at this; exact (Finset.notMem_empty v this).elim
            · have : v ∈ FP := Finset.mem_inter.mpr ⟨hv, hvP⟩
              rw [hFPeq] at this
              rcases Finset.mem_insert.mp this with rfl | hv2
              · exact Finset.mem_insert_self _ _
              · rw [Finset.mem_singleton.mp hv2]
                exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · rcases Finset.mem_insert.mp hvT with rfl | hv23
              · exact Finset.mem_insert_of_mem
                  (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
              · rw [Finset.mem_singleton.mp hv23]
                exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          · intro hv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact hq1F
            · exact hq2F
            · exact (Finset.mem_inter.mp (hFT2 ▸ (by decide : (22 : Fin 24) ∈ g24TSet))).1
            · exact (Finset.mem_inter.mp (hFT2 ▸ (by decide : (23 : Fin 24) ∈ g24TSet))).1
        let M := (1 <<< q1.val) ||| (1 <<< q2.val) ||| (1 <<< 22) ||| (1 <<< 23)
        have hnot : ∀ a ∈ g24PSet, ∀ b ∈ g24PSet,
            g24IsFortMask ((1 <<< a.val) ||| (1 <<< b.val) ||| (1 <<< 22) ||| (1 <<< 23)) =
              false := by
          decide
        have hbit : ∀ v : Fin 24, M.testBit v.val = decide (v ∈ F) := by
          intro v
          rw [hFeq]
          simp only [M, Nat.testBit_or, testBit_one_shiftLeft_fin,
            show ((1 <<< 22 : ℕ).testBit v.val) = decide (v =
              22) from testBit_one_shiftLeft_fin 22 v,
            show ((1 <<< 23 : ℕ).testBit v.val) = decide (v =
              23) from testBit_one_shiftLeft_fin 23 v,
            Finset.mem_insert, Finset.mem_singleton]
          by_cases h1 : v = q1 <;> by_cases h2 : v = q2 <;>
            by_cases h3 : v = 22 <;> by_cases h4 : v = 23 <;> simp [h1, h2, h3, h4]
        have htrue := isFortMask_eq_true_of_isFort hF hbit
        rw [hnot q1 hq1P q2 hq2P] at htrue
        exact Bool.false_ne_true htrue
      · -- `l = 1`: `FL = {a}`, line `a` has 3 points in `g24PSet`, leaving `r ∈ a \ FP`
        -- with unique neighbor `a`.
        obtain ⟨a, hFLa⟩ := Finset.card_eq_one.mp hl
        have haF : a ∈ F := (Finset.mem_inter.mp (hFLa ▸ Finset.mem_singleton_self a)).1
        have haL : a ∈ g24LSet := (Finset.mem_inter.mp (hFLa ▸ Finset.mem_singleton_self a)).2
        have h3 : (g24PSet.filter (g24Graph.Adj a)).card = 3 :=
          (by decide : ∀ w ∈ g24LSet, (g24PSet.filter (g24Graph.Adj w)).card = 3) a haL
        obtain ⟨r, hrA, hrFP⟩ :=
          Finset.exists_mem_notMem_of_card_lt_card
            (by omega : FP.card < (g24PSet.filter (g24Graph.Adj a)).card)
        have hrP : r ∈ g24PSet := (Finset.mem_filter.mp hrA).1
        have har : g24Graph.Adj a r := (Finset.mem_filter.mp hrA).2
        have hrF : r ∉ F := fun h ↦ hrFP (Finset.mem_inter.mpr ⟨h, hrP⟩)
        refine not_isFort_of_unique_nbr hrF haF har.symm ?_ hF
        intro z hzF hrz
        have hzL : z ∈ g24LSet :=
          (by decide : ∀ u ∈ g24PSet, ∀ w : Fin 24, g24Graph.Adj u w → w ∈ g24LSet) r hrP z hrz
        have hzFL : z ∈ FL := Finset.mem_inter.mpr ⟨hzF, hzL⟩
        rw [hFLa, Finset.mem_singleton] at hzFL
        exact hzFL
      · -- `l = 2`: `FL = {a₁, a₂}`, symmetric-difference lemma!
        obtain ⟨a1, a2, ha12, hFLeq⟩ := Finset.card_eq_two.mp hl
        have ha1m : a1 ∈ FL := by rw [hFLeq]; simp
        have ha2m : a2 ∈ FL := by rw [hFLeq]; simp
        have ha1L : a1 ∈ g24LSet := (Finset.mem_inter.mp ha1m).2
        have ha2L : a2 ∈ g24LSet := (Finset.mem_inter.mp ha2m).2
        exact no_fort_of_two_lines ha1L ha2L ha12 hFLeq (by change FP.card ≤ 3; omega) hF
      · -- `l = 3`: `FT = ∅`, and 6 lines in `g24LSet` hit exactly 1 of `{q₁, q₂}` (`3 < 6`).
        have hFT0 : FT = ∅ := Finset.card_eq_zero.mp (by omega)
        set H := g24LSet.filter (fun a ↦ decide (g24Graph.Adj a q1) ≠ decide (g24Graph.Adj a q2))
        have hH6 : H.card = 6 :=
          (by decide : ∀ u ∈ g24PSet, ∀ v ∈ g24PSet, u ≠ v →
            (g24LSet.filter (fun a ↦ decide (g24Graph.Adj a u) ≠ decide (g24Graph.Adj a v))).card =
              6)
            q1 hq1P q2 hq2P hq12
        obtain ⟨a, haH, haFL⟩ :=
          Finset.exists_mem_notMem_of_card_lt_card (by omega : FL.card < H.card)
        have haL : a ∈ g24LSet := (Finset.mem_filter.mp haH).1
        have haDiff : decide (g24Graph.Adj a q1) ≠ decide (g24Graph.Adj a q2) :=
          (Finset.mem_filter.mp haH).2
        have haF : a ∉ F := fun h ↦ haFL (Finset.mem_inter.mpr ⟨h, haL⟩)
        have ha_nbr_P : ∀ z ∈ F, g24Graph.Adj a z → z ∈ FP := by
          intro z hzF haz
          rcases vertex_partition z with rfl | hzL | hzP | hzT
          · exact (h0 hzF).elim
          · exact ((by decide : ∀ w ∈ g24LSet, ∀ u ∈ g24LSet,
            ¬ g24Graph.Adj w u) a haL z hzL haz).elim
          · exact Finset.mem_inter.mpr ⟨hzF, hzP⟩
          · have : z ∈ FT := Finset.mem_inter.mpr ⟨hzF, hzT⟩
            rw [hFT0] at this; exact (Finset.notMem_empty z this).elim
        by_cases h1 : g24Graph.Adj a q1
        · have h2 : ¬ g24Graph.Adj a q2 := fun h2 ↦ haDiff (by simp [h1, h2])
          refine not_isFort_of_unique_nbr haF hq1F h1 ?_ hF
          intro z hzF haz
          have hzFP := ha_nbr_P z hzF haz
          rw [hFPeq, Finset.mem_insert, Finset.mem_singleton] at hzFP
          rcases hzFP with rfl | rfl
          · rfl
          · exact (h2 haz).elim
        · have h2 : g24Graph.Adj a q2 := by
            by_contra h2; exact haDiff (by simp [h1, h2])
          refine not_isFort_of_unique_nbr haF hq2F h2 ?_ hF
          intro z hzF haz
          have hzFP := ha_nbr_P z hzF haz
          rw [hFPeq, Finset.mem_insert, Finset.mem_singleton] at hzFP
          rcases hzFP with rfl | rfl
          · exact (h1 haz).elim
          · rfl
    · -- Subcase `p = 3`: `FP = {q₁, q₂, q₃}`, `FL.card + FT.card = 2`, so `FL.card ∈ {0, 1, 2}`.
      obtain ⟨q1, q2, q3, _, _, _, hFPeq⟩ := Finset.card_eq_three.mp hp
      have hq1m : q1 ∈ FP := by rw [hFPeq]; simp
      have hq2m : q2 ∈ FP := by rw [hFPeq]; simp
      have hq3m : q3 ∈ FP := by rw [hFPeq]; simp
      have hq1P : q1 ∈ g24PSet := (Finset.mem_inter.mp hq1m).2
      have hq2P : q2 ∈ g24PSet := (Finset.mem_inter.mp hq2m).2
      have hq3P : q3 ∈ g24PSet := (Finset.mem_inter.mp hq3m).2
      have hq1F : q1 ∈ F := (Finset.mem_inter.mp hq1m).1
      have hq2F : q2 ∈ F := (Finset.mem_inter.mp hq2m).1
      have hq3F : q3 ∈ F := (Finset.mem_inter.mp hq3m).1
      have hFL_le2 : FL.card ≤ 2 := by omega
      interval_cases hl : FL.card
      · -- `l = 0, t = 2`: `F = {q₁, q₂, q₃, 22, 23}` (`9³ = 729` checks).
        have hFL0 : FL = ∅ := Finset.card_eq_zero.mp hl
        have hFT2 : FT = g24TSet := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
          (by rw [(by decide : g24TSet.card = 2)]; omega)
        have hFeq : F = {q1, q2, q3, 22, 23} := by
          ext v
          constructor
          · intro hv
            rcases vertex_partition v with rfl | hvL | hvP | hvT
            · exact (h0 hv).elim
            · have : v ∈ FL := Finset.mem_inter.mpr ⟨hv, hvL⟩
              rw [hFL0] at this; exact (Finset.notMem_empty v this).elim
            · have : v ∈ FP := Finset.mem_inter.mpr ⟨hv, hvP⟩
              rw [hFPeq] at this
              rcases Finset.mem_insert.mp this with rfl | hv2
              · exact Finset.mem_insert_self _ _
              · rcases Finset.mem_insert.mp hv2 with rfl | hv3
                · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
                · rw [Finset.mem_singleton.mp hv3]
                  exact Finset.mem_insert_of_mem
                    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            · rcases Finset.mem_insert.mp hvT with rfl | hv23
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
              · rw [Finset.mem_singleton.mp hv23]
                exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_insert_of_mem
                    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
          · intro hv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact hq1F
            · exact hq2F
            · exact hq3F
            · exact (Finset.mem_inter.mp (hFT2 ▸ (by decide : (22 : Fin 24) ∈ g24TSet))).1
            · exact (Finset.mem_inter.mp (hFT2 ▸ (by decide : (23 : Fin 24) ∈ g24TSet))).1
        let M := (1 <<< q1.val) ||| (1 <<< q2.val) ||| (1 <<< q3.val) ||| (1 <<< 22) ||| (1 <<< 23)
        have hnot : ∀ a ∈ g24PSet, ∀ b ∈ g24PSet, ∀ c ∈ g24PSet,
            g24IsFortMask ((1 <<< a.val) ||| (1 <<< b.val) ||| (1 <<< c.val) |||
              (1 <<< 22) ||| (1 <<< 23)) = false := by decide
        have hbit : ∀ v : Fin 24, M.testBit v.val = decide (v ∈ F) := by
          intro v
          rw [hFeq]
          simp only [M, Nat.testBit_or, testBit_one_shiftLeft_fin,
            show ((1 <<< 22 : ℕ).testBit v.val) = decide (v =
              22) from testBit_one_shiftLeft_fin 22 v,
            show ((1 <<< 23 : ℕ).testBit v.val) = decide (v =
              23) from testBit_one_shiftLeft_fin 23 v,
            Finset.mem_insert, Finset.mem_singleton]
          by_cases h1 : v = q1 <;> by_cases h2 : v = q2 <;> by_cases h3 : v = q3 <;>
            by_cases h4 : v = 22 <;> by_cases h5 : v = 23 <;> simp [h1, h2, h3, h4, h5]
        have htrue := isFortMask_eq_true_of_isFort hF hbit
        rw [hnot q1 hq1P q2 hq2P q3 hq3P] at htrue
        exact Bool.false_ne_true htrue
      · -- `l = 1, t = 1`: `FL = {a}`, `FT = {t₀}`. Either `∃ r ∈ line(a) \ FP` (unique nbr `a`),
        -- or `FP = line(a)` (`12 × 2 = 24` checks).
        obtain ⟨a, hFLa⟩ := Finset.card_eq_one.mp hl
        have haF : a ∈ F := (Finset.mem_inter.mp (hFLa ▸ Finset.mem_singleton_self a)).1
        have haL : a ∈ g24LSet := (Finset.mem_inter.mp (hFLa ▸ Finset.mem_singleton_self a)).2
        have hFT1 : FT.card = 1 := by omega
        obtain ⟨t0, hFTt⟩ := Finset.card_eq_one.mp hFT1
        have ht0F : t0 ∈ F := (Finset.mem_inter.mp (hFTt ▸ Finset.mem_singleton_self t0)).1
        have ht0T : t0 ∈ g24TSet := (Finset.mem_inter.mp (hFTt ▸ Finset.mem_singleton_self t0)).2
        by_cases hsubA : g24PSet.filter (g24Graph.Adj a) ⊆ FP
        · have hAeq : g24PSet.filter (g24Graph.Adj a) = FP := Finset.eq_of_subset_of_card_le hsubA
            (by rw [hp]; exact (by decide : ∀ w ∈ g24LSet, 3 ≤
              (g24PSet.filter (g24Graph.Adj w)).card) a haL)
          have hFeq : F = insert a (insert t0 (g24PSet.filter (g24Graph.Adj a))) := by
            ext v
            constructor
            · intro hv
              rcases vertex_partition v with rfl | hvL | hvP | hvT
              · exact (h0 hv).elim
              · have : v ∈ FL := Finset.mem_inter.mpr ⟨hv, hvL⟩
                rw [hFLa, Finset.mem_singleton] at this
                rw [this]; exact Finset.mem_insert_self _ _
              · have : v ∈ FP := Finset.mem_inter.mpr ⟨hv, hvP⟩
                rw [← hAeq] at this
                exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem this)
              · have : v ∈ FT := Finset.mem_inter.mpr ⟨hv, hvT⟩
                rw [hFTt, Finset.mem_singleton] at this
                rw [this]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · intro hv
              rcases Finset.mem_insert.mp hv with rfl | hv1
              · exact haF
              · rcases Finset.mem_insert.mp hv1 with rfl | hv2
                · exact ht0F
                · rw [hAeq] at hv2
                  exact (Finset.mem_inter.mp hv2).1
          let M := (1 <<< a.val) ||| (1 <<< t0.val) ||| (g24AdjMask a &&& 4186112)
          have hnot : ∀ x ∈ g24LSet, ∀ y ∈ g24TSet,
              g24IsFortMask ((1 <<< x.val) ||| (1 <<< y.val) ||| (g24AdjMask x &&& 4186112)) =
                false := by
            decide
          have hbit : ∀ v : Fin 24, M.testBit v.val = decide (v ∈ F) := by
            intro v
            rw [hFeq]
            simp only [M, Nat.testBit_or, testBit_one_shiftLeft_fin, testBit_linePtsMask a haL v,
              Finset.mem_insert]
            by_cases h1 : v = a <;> by_cases h2 : v = t0 <;>
              by_cases h3 : v ∈ g24PSet.filter (g24Graph.Adj a) <;> simp [h1, h2, h3]
          have htrue := isFortMask_eq_true_of_isFort hF hbit
          rw [hnot a haL t0 ht0T] at htrue
          exact Bool.false_ne_true htrue
        · obtain ⟨r, hrA, hrFP⟩ := Finset.not_subset.mp hsubA
          have hrP : r ∈ g24PSet := (Finset.mem_filter.mp hrA).1
          have har : g24Graph.Adj a r := (Finset.mem_filter.mp hrA).2
          have hrF : r ∉ F := fun h ↦ hrFP (Finset.mem_inter.mpr ⟨h, hrP⟩)
          refine not_isFort_of_unique_nbr hrF haF har.symm ?_ hF
          intro z hzF hrz
          have hzL : z ∈ g24LSet :=
            (by decide : ∀ u ∈ g24PSet, ∀ w : Fin 24, g24Graph.Adj u w → w ∈ g24LSet) r hrP z hrz
          have hzFL : z ∈ FL := Finset.mem_inter.mpr ⟨hzF, hzL⟩
          rw [hFLa, Finset.mem_singleton] at hzFL
          exact hzFL
      · -- `l = 2`: `FL = {a₁, a₂}`, symmetric-difference lemma!
        obtain ⟨a1, a2, ha12, hFLeq⟩ := Finset.card_eq_two.mp hl
        have ha1m : a1 ∈ FL := by rw [hFLeq]; simp
        have ha2m : a2 ∈ FL := by rw [hFLeq]; simp
        have ha1L : a1 ∈ g24LSet := (Finset.mem_inter.mp ha1m).2
        have ha2L : a2 ∈ g24LSet := (Finset.mem_inter.mp ha2m).2
        exact no_fort_of_two_lines ha1L ha2L ha12 hFLeq (by change FP.card ≤ 3; omega) hF

/-- Lower bound `6 ≤ minFortNumber g24Graph`: no fort of `g24Graph` has cardinality `≤ 5`. -/
theorem g24Graph_six_le_minFortNumber : 6 ≤ minFortNumber g24Graph := by
  refine g24Graph.le_minFortNumber_iff.mpr fun F hF ↦ ?_
  set T := (Set.toFinite F).toFinset
  have hTF : (T : Set (Fin 24)) = F := Set.Finite.coe_toFinset (Set.toFinite F)
  have hcard : F.ncard = T.card := by rw [← hTF, Set.ncard_coe_finset]
  rw [hcard]
  by_contra hlt
  have hle5 : T.card ≤ 5 := by omega
  have hFT : IsFort g24Graph (T : Set (Fin 24)) := hTF.symm ▸ hF
  have hne : T.Nonempty := by
    obtain ⟨v, hv⟩ := hFT.nonempty
    exact ⟨v, hv⟩
  by_cases h0 : (0 : Fin 24) ∈ T
  · exact no_small_fort_zero_mem hle5 h0 hFT
  · exact no_small_fort_zero_notMem hne hle5 h0 hFT

/-- **Exact minimum fort number**: `f̲(g24Graph) = 6`. -/
theorem g24Graph_minFortNumber : minFortNumber g24Graph = 6 :=
  le_antisymm g24Graph_minFortNumber_le_six g24Graph_six_le_minFortNumber


/-- **Main Theorem 1 (Refutation of Unproved Premise `A`)**:
`LargeMinFortMarginalObsConjecture` is **false**, witnessed by the 24-vertex graph `g24Graph`
with `minFortNumber g24Graph = 6 ≥ 4`, `powerDomNumber g24Graph = 3`, and `marginalObs g24Graph 2 =
  3 < 4`. -/
theorem not_largeMinFortMarginalObsConjecture : ¬ LargeMinFortMarginalObsConjecture := by
  intro hconj
  rw [SimpleGraph.largeMinFortMarginalObsConjecture_def] at hconj
  have h4 := hconj g24Graph (by rw [g24Graph_minFortNumber]; omega) 2 (by omega)
    (by rw [g24Graph_powerDomNumber]; omega)
  have hsub : (2 - 1 : ℕ) = 1 := rfl
  rw [hsub, g24Graph_powerDomMaxObs_two, g24Graph_powerDomMaxObs_one] at h4
  omega

/-- Because `LargeMinFortMarginalObsConjecture` is provably false, every conditional theorem taking
it as a hypothesis is vacuously true (`False → P`). -/
theorem section_4_conditional_hypothesis_vacuous (P : Prop) :
    LargeMinFortMarginalObsConjecture → P :=
  fun hconj ↦ False.elim (not_largeMinFortMarginalObsConjecture hconj)

/-- The Section 4 `β`-best threshold expression evaluated on `g24Graph` equals `1 / 5`. -/
theorem g24Graph_section_4_beta_threshold_eq :
    max (1 / 4 - ((minFortNumber g24Graph : ℝ) - 4) /
        (4 * ((minFortNumber g24Graph : ℝ) + 4 * (powerDomNumber g24Graph : ℝ) - 8)))
      ((powerDomNumber g24Graph : ℝ) / (Fintype.card (Fin 24) : ℝ)) = 1 / 5 := by
  rw [g24Graph_minFortNumber, g24Graph_powerDomNumber, Fintype.card_fin]
  norm_num

/-- Placing a single PMU at the hub `{0}` in `g24Graph` has PMU cost `1 + 9 β`. -/
theorem g24Graph_pmuCost_zero (β : ℝ) :
    pmuCost g24Graph ({0} : Finset (Fin 24)) β = 1 + 9 * β := by
  rw [pmuCost_apply, Finset.card_singleton, Finset.coe_singleton,
    g24Graph_ncard_powerDomClosure_zero, Fintype.card_fin]
  norm_num
  linarith

/-- Every minimum power dominating set `S` of `g24Graph` has PMU cost `3` independent of `β`. -/
theorem g24Graph_pmuCost_of_minPowerDominatingSet {S : Finset (Fin 24)}
    (hS : IsPowerDominatingSet g24Graph (S : Set (Fin 24)))
    (hcard : S.card = powerDomNumber g24Graph) (β : ℝ) :
    pmuCost g24Graph S β = 3 := by
  rw [pmuCost_of_isPowerDominatingSet hS β, hcard, g24Graph_powerDomNumber]
  norm_num

/-- For every `β < 2 / 9`, the 1-PMU hub placement `{0}` has strictly lower cost than every
minimum power dominating set of `g24Graph`. -/
theorem g24Graph_pmuCost_zero_lt_minPDS {S : Finset (Fin 24)}
    (hS : IsPowerDominatingSet g24Graph (S : Set (Fin 24)))
    (hcard : S.card = powerDomNumber g24Graph) {β : ℝ} (hβ : β < 2 / 9) :
    pmuCost g24Graph ({0} : Finset (Fin 24)) β < pmuCost g24Graph S β := by
  rw [g24Graph_pmuCost_zero, g24Graph_pmuCost_of_minPowerDominatingSet hS hcard]
  linarith

/-- Consequently, for every `β < 2 / 9` (including every `β ∈ [1 / 5, 2 / 9)`), no minimum power
dominating set of `g24Graph` is `β`-best. -/
theorem g24Graph_not_isBetaBest_of_lt {S : Finset (Fin 24)}
    (hS : IsPowerDominatingSet g24Graph (S : Set (Fin 24)))
    (hcard : S.card = powerDomNumber g24Graph) {β : ℝ} (hβ : β < 2 / 9) :
    ¬ IsBetaBest g24Graph β S := by
  intro hbest
  have hle := (isBetaBest_iff g24Graph β S).mp hbest ({0} : Finset (Fin 24))
  have hlt := g24Graph_pmuCost_zero_lt_minPDS hS hcard hβ
  linarith

/-- In particular, at the exact Section 4 threshold `β = 1 / 5`, no minimum power dominating set of
`g24Graph` is `β`-best. -/
theorem g24Graph_not_isBetaBest_at_section_4_threshold {S : Finset (Fin 24)}
    (hS : IsPowerDominatingSet g24Graph (S : Set (Fin 24)))
    (hcard : S.card = powerDomNumber g24Graph) :
    ¬ IsBetaBest g24Graph
      (max (1 / 4 - ((minFortNumber g24Graph : ℝ) - 4) /
          (4 * ((minFortNumber g24Graph : ℝ) + 4 * (powerDomNumber g24Graph : ℝ) - 8)))
        ((powerDomNumber g24Graph : ℝ) / (Fintype.card (Fin 24) : ℝ))) S := by
  rw [g24Graph_section_4_beta_threshold_eq]
  exact g24Graph_not_isBetaBest_of_lt hS hcard (by norm_num)

/-- **Main Theorem 2 (Refutation of the Downstream Section 4 `β`-Best Threshold)**:
Even when restricted to connected finite simple graphs of minimum degree at least `4` with
`minFortNumber G ≥ 4` and `powerDomNumber G ≥ 2`, the Section 4 `β`-best threshold claim is
**false**: on `g24Graph`, at `β = 1 / 5` (which attains the Section 4 threshold), the minimum power
dominating set `{0, 1, 2}` is NOT `β`-best (`C(g24Graph; {0}, 1/5) = 14/5 = 2.8 < 3 =
  C(g24Graph; {0,1,2}, 1/5)`). -/
theorem not_section_4_beta_threshold_unconditional :
    ¬ (∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.Connected →
        (∀ v : Fin n, 4 ≤ G.degree v) →
        4 ≤ minFortNumber G →
        2 ≤ powerDomNumber G →
        ∀ {β : ℝ},
          max (1 / 4 - ((minFortNumber G : ℝ) - 4) /
              (4 * ((minFortNumber G : ℝ) + 4 * (powerDomNumber G : ℝ) - 8)))
            ((powerDomNumber G : ℝ) / (Fintype.card (Fin n) : ℝ)) ≤ β →
          ∀ {S : Finset (Fin n)}, IsPowerDominatingSet G (S : Set (Fin n)) →
            S.card = powerDomNumber G → IsBetaBest G β S) := by
  intro hall
  have hbest := hall g24Graph g24Graph_connected g24Graph_four_le_degree
    (by rw [g24Graph_minFortNumber]; omega)
    (by rw [g24Graph_powerDomNumber]; omega)
    (β := (1 / 5 : ℝ))
    (by rw [g24Graph_section_4_beta_threshold_eq])
    (S := ({0, 1, 2} : Finset (Fin 24)))
    g24Graph_isPowerDominatingSet_012
    (by rw [g24Graph_powerDomNumber]; decide)
  exact g24Graph_not_isBetaBest_of_lt g24Graph_isPowerDominatingSet_012
    (by rw [g24Graph_powerDomNumber]; decide) (by norm_num) hbest


end Papers.arxiv_2601_19775
