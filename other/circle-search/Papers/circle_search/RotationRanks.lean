module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Why Thirds Cost More Than Quarters in Search on a Circle",
Hexagon 2612.05288v1 (2026), https://hexagonmath.org/2612.05288v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/circle-search/tree/c328901d24a212e05a3e06dbf5cebd93ecfb167e
-/

public import Papers.circle_search.RotationRanks1

/-!
# RotationRanks

Part of the Lean 4 formalization of `other/circle-search` (Hexagon `2612.05288v1`).
-/

namespace Papers.circle_search

@[expose] public section

namespace RotationRanks

/-! ## Section 6: Rank-Space Cyclic Arcs, Actual Bit-Count Length `d_i`, and Equation (5) -/

/-- The start rank of test `i : Fin (N - 1)`, namely `rank (i + 1)` (corresponding to `t_{i+1}`). -/
noncomputable def testStartRank (N : ℕ) (α : ℝ) (i : Fin (N - 1)) : Fin N :=
  rank N α ⟨i.val + 1, by have := i.isLt; omega⟩

/-- The end rank of test `i : Fin (N - 1)`, namely `rank i` (corresponding to `t_i`). -/
noncomputable def testEndRank (N : ℕ) (α : ℝ) (i : Fin (N - 1)) : Fin N :=
  rank N α ⟨i.val, by have := i.isLt; omega⟩

/-- Membership of rank `r` in the half-open cyclic rank arc `[s, e)` on `Fin N`. -/
def inCyclicRankArc {N : ℕ} (s e r : Fin N) : Prop :=
  (s ≤ e ∧ s ≤ r ∧ r < e) ∨ (e < s ∧ (s ≤ r ∨ r < e))

instance {N : ℕ} (s e r : Fin N) : Decidable (inCyclicRankArc s e r) := by
  unfold inCyclicRankArc
  infer_instance

/-- Cyclic distance from rank `s` to rank `e` modulo `N`. -/
def cyclicRankDist {N : ℕ} (s e : Fin N) : ℕ :=
  if s ≤ e then e.val - s.val else N - s.val + e.val

/-- Actual count of cells `r : Fin N` on which queried bit `i` evaluates to `1`.
Not defined as a closed form: this directly counts cells with `w_i = 1`. -/
noncomputable def testCellCount (N : ℕ) (α : ℝ) (hα : Irrational α) (i : Fin (N - 1)) : ℕ :=
  (Finset.univ.filter (fun r : Fin N => cellWord N α hα r i = 1)).card

theorem testStartRank_ne_testEndRank (N : ℕ) {α : ℝ} (hα : Irrational α)
    (i : Fin (N - 1)) : testStartRank N α i ≠ testEndRank N α i := by
  intro h
  have hinj := rank_injective N hα h
  have hval := congrArg Fin.val hinj
  dsimp at hval
  omega

theorem wordBit_eq_one_iff_inCyclicRankArc (N : ℕ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hα : Irrational α)
    (i : Fin (N - 1)) (r : Fin N) {x : ℝ} (hx : x ∈ cell N α hα r) :
    wordBit α i.val x = 1 ↔
      inCyclicRankArc (testStartRank N α i) (testEndRank N α i) r := by
  have hxI : x ∈ Set.Ico (0 : ℝ) 1 := cell_subset_Ico N hα r hx
  rw [wordBit_eq_one_iff_mem_cyclicIco hα0 hα1 i.val hxI]
  set s : Fin N := testStartRank N α i
  set e : Fin N := testEndRank N α i
  have hi := i.isLt
  have hs : sortedCut N α hα s = cutPoint α (i.val + 1) :=
    sortedCut_rank N hα ⟨i.val + 1, by omega⟩
  have he : sortedCut N α hα e = cutPoint α i.val :=
    sortedCut_rank N hα ⟨i.val, by omega⟩
  rw [← hs, ← he]
  have hle_iff : sortedCut N α hα s ≤ sortedCut N α hα e ↔ s ≤ e :=
    (sortedCut_strictMono N hα).le_iff_le
  have hs_le : sortedCut N α hα s ≤ x ↔ s ≤ r :=
    sortedCut_le_iff_le_of_mem_cell N hα r s hx
  have he_lt : x < sortedCut N α hα e ↔ r < e :=
    lt_sortedCut_iff_lt_of_mem_cell N hα r e hx
  unfold cyclicIco inCyclicRankArc
  rcases le_or_gt s e with hse | hes
  · have hcut : sortedCut N α hα s ≤ sortedCut N α hα e := hle_iff.mpr hse
    rw [ite_eq_left hcut]
    simp only [Set.mem_Ico, hs_le, he_lt]
    constructor
    · intro h; exact Or.inl ⟨hse, h⟩
    · intro h
      rcases h with ⟨_, h1⟩ | ⟨hgt, _⟩
      · exact h1
      · exact False.elim (not_lt_of_ge hse hgt)
  · have hnot : ¬ sortedCut N α hα s ≤ sortedCut N α hα e := by
      rw [hle_iff]
      exact not_le_of_gt hes
    rw [ite_eq_right hnot]
    simp only [Set.mem_union, Set.mem_Ico, hs_le, he_lt]
    constructor
    · intro h
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inr ⟨hes, Or.inl h1⟩
      · exact Or.inr ⟨hes, Or.inr h2⟩
    · intro h
      rcases h with ⟨hle', _⟩ | ⟨_, h1 | h2⟩
      · exact False.elim (not_le_of_gt hes hle')
      · exact Or.inl ⟨h1, hxI.2⟩
      · exact Or.inr ⟨hxI.1, h2⟩

theorem cellWord_eq_one_iff_inCyclicRankArc (N : ℕ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hα : Irrational α)
    (i : Fin (N - 1)) (r : Fin N) :
    cellWord N α hα r i = 1 ↔
      inCyclicRankArc (testStartRank N α i) (testEndRank N α i) r :=
  wordBit_eq_one_iff_inCyclicRankArc N hα0 hα1 hα i r (sortedCut_mem_cell N hα r)

theorem cyclicRankDist_lt {N : ℕ} (s e : Fin N) : cyclicRankDist s e < N := by
  unfold cyclicRankDist
  split_ifs with h
  · have := e.isLt; omega
  · have hgt : e.val < s.val := Fin.lt_def.mp (lt_of_not_ge h)
    have := s.isLt
    omega

theorem cyclicRankDist_pos_of_ne {N : ℕ} {s e : Fin N} (hne : s ≠ e) :
    0 < cyclicRankDist s e := by
  unfold cyclicRankDist
  split_ifs with h
  · have hlt : s.val < e.val := Fin.lt_def.mp (lt_of_le_of_ne h hne)
    omega
  · have := s.isLt
    omega

theorem cyclicRankDist_add_symm {N : ℕ} {s e : Fin N} (hne : s ≠ e) :
    cyclicRankDist s e + cyclicRankDist e s = N := by
  unfold cyclicRankDist
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : s ≤ e := le_of_lt hlt
    have h2 : ¬ e ≤ s := not_le_of_gt hlt
    rw [ite_eq_left h1, ite_eq_right h2]
    have hval : s.val < e.val := Fin.lt_def.mp hlt
    have := e.isLt
    omega
  · have h1 : ¬ s ≤ e := not_le_of_gt hgt
    have h2 : e ≤ s := le_of_lt hgt
    rw [ite_eq_right h1, ite_eq_left h2]
    have hval : e.val < s.val := Fin.lt_def.mp hgt
    have := s.isLt
    omega

theorem add_cyclicRankDist_mod {N : ℕ} (s e : Fin N) :
    (s.val + cyclicRankDist s e) % N = e.val := by
  unfold cyclicRankDist
  split_ifs with h
  · have hle : s.val ≤ e.val := Fin.le_def.mp h
    have hsum : s.val + (e.val - s.val) = e.val := by omega
    rw [hsum, Nat.mod_eq_of_lt e.isLt]
  · have hgt : e.val < s.val := Fin.lt_def.mp (lt_of_not_ge h)
    have hs : s.val < N := s.isLt
    have hsum : s.val + (N - s.val + e.val) = N + e.val := by omega
    rw [hsum, mod_eq_sub_of_ge_of_lt_two_mul (by omega) (by omega)]
    omega

theorem mod_offset_inj {N : ℕ} (s : Fin N) {k₁ k₂ : ℕ} (hk₁ : k₁ < N) (hk₂ : k₂ < N)
    (heq : (s.val + k₁) % N = (s.val + k₂) % N) : k₁ = k₂ := by
  have hs : s.val < N := s.isLt
  by_cases h1 : s.val + k₁ < N
  · rw [Nat.mod_eq_of_lt h1] at heq
    by_cases h2 : s.val + k₂ < N
    · rw [Nat.mod_eq_of_lt h2] at heq; omega
    · rw [mod_eq_sub_of_ge_of_lt_two_mul (by omega) (by omega)] at heq; omega
  · rw [mod_eq_sub_of_ge_of_lt_two_mul (by omega) (by omega)] at heq
    by_cases h2 : s.val + k₂ < N
    · rw [Nat.mod_eq_of_lt h2] at heq; omega
    · rw [mod_eq_sub_of_ge_of_lt_two_mul (by omega) (by omega)] at heq; omega

theorem inCyclicRankArc_iff_exists_offset {N : ℕ} (s e r : Fin N) :
    inCyclicRankArc s e r ↔ ∃ k : ℕ, k < cyclicRankDist s e ∧ r.val = (s.val + k) % N := by
  have hs : s.val < N := s.isLt
  have he : e.val < N := e.isLt
  have hr : r.val < N := r.isLt
  unfold inCyclicRankArc cyclicRankDist
  rcases le_or_gt s e with hse | hes
  · have hle : s.val ≤ e.val := Fin.le_def.mp hse
    rw [ite_eq_left hse]
    constructor
    · intro h
      rcases h with ⟨_, hsr, hre⟩ | ⟨hgt, _⟩
      · have hsr' : s.val ≤ r.val := Fin.le_def.mp hsr
        have hre' : r.val < e.val := Fin.lt_def.mp hre
        refine ⟨r.val - s.val, by omega, ?_⟩
        have : s.val + (r.val - s.val) = r.val := by omega
        rw [this, Nat.mod_eq_of_lt hr]
      · exact False.elim (not_lt_of_ge hse hgt)
    · rintro ⟨k, hk, hrk⟩
      rw [Nat.mod_eq_of_lt (by omega)] at hrk
      exact Or.inl ⟨hse, Fin.le_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
  · have hgt : e.val < s.val := Fin.lt_def.mp hes
    rw [ite_eq_right (not_le_of_gt hes)]
    constructor
    · intro h
      rcases h with ⟨hle', _⟩ | ⟨_, hsr | hre⟩
      · exact False.elim (not_le_of_gt hes hle')
      · have hsr' : s.val ≤ r.val := Fin.le_def.mp hsr
        refine ⟨r.val - s.val, by omega, ?_⟩
        have : s.val + (r.val - s.val) = r.val := by omega
        rw [this, Nat.mod_eq_of_lt hr]
      · have hre' : r.val < e.val := Fin.lt_def.mp hre
        refine ⟨N - s.val + r.val, by omega, ?_⟩
        have hsum : s.val + (N - s.val + r.val) = N + r.val := by omega
        rw [hsum, mod_eq_sub_of_ge_of_lt_two_mul (by omega) (by omega)]
        omega
    · rintro ⟨k, hk, hrk⟩
      by_cases hwrap : s.val + k < N
      · rw [Nat.mod_eq_of_lt hwrap] at hrk
        exact Or.inr ⟨hes, Or.inl (Fin.le_def.mpr (by omega))⟩
      · rw [mod_eq_sub_of_ge_of_lt_two_mul (by omega) (by omega)] at hrk
        exact Or.inr ⟨hes, Or.inr (Fin.lt_def.mpr (by omega))⟩

theorem card_filter_inCyclicRankArc {N : ℕ} (s e : Fin N) :
    (Finset.univ.filter (fun r : Fin N => inCyclicRankArc s e r)).card =
      cyclicRankDist s e := by
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le s.val) s.isLt
  let f : Fin (cyclicRankDist s e) → Fin N :=
    fun k => ⟨(s.val + k.val) % N, Nat.mod_lt _ hN⟩
  have hfinj : Function.Injective f := by
    intro k₁ k₂ heq
    have hval : (s.val + k₁.val) % N = (s.val + k₂.val) % N := congrArg Fin.val heq
    have hdlt : cyclicRankDist s e < N := cyclicRankDist_lt s e
    exact Fin.ext (mod_offset_inj s (lt_trans k₁.isLt hdlt) (lt_trans k₂.isLt hdlt) hval)
  have himg : Finset.univ.image f =
      Finset.univ.filter (fun r : Fin N => inCyclicRankArc s e r) := by
    ext r
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    rw [inCyclicRankArc_iff_exists_offset]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k.val, k.isLt, rfl⟩
    · rintro ⟨k, hk, hrk⟩
      exact ⟨⟨k, hk⟩, Fin.ext hrk.symm⟩
  rw [← himg, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]

theorem testCellCount_eq_cyclicRankDist (N : ℕ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hα : Irrational α) (i : Fin (N - 1)) :
    testCellCount N α hα i =
      cyclicRankDist (testStartRank N α i) (testEndRank N α i) := by
  unfold testCellCount
  have hfilt :
      Finset.univ.filter (fun r : Fin N => cellWord N α hα r i = 1) =
      Finset.univ.filter (fun r : Fin N =>
        inCyclicRankArc (testStartRank N α i) (testEndRank N α i) r) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact cellWord_eq_one_iff_inCyclicRankArc N hα0 hα1 hα i r
  rw [hfilt, card_filter_inCyclicRankArc]

theorem testEndRank_val_eq_add_testCellCount_mod (N : ℕ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hα : Irrational α) (i : Fin (N - 1)) :
    (testEndRank N α i).val =
      ((testStartRank N α i).val + testCellCount N α hα i) % N := by
  rw [testCellCount_eq_cyclicRankDist N hα0 hα1 hα i, add_cyclicRankDist_mod]

theorem wordBit_eq_one_iff_exists_offset (N : ℕ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hα : Irrational α)
    (i : Fin (N - 1)) (r : Fin N) {x : ℝ} (hx : x ∈ cell N α hα r) :
    wordBit α i.val x = 1 ↔
      ∃ k : ℕ, k < testCellCount N α hα i ∧
        r.val = ((testStartRank N α i).val + k) % N := by
  rw [wordBit_eq_one_iff_inCyclicRankArc N hα0 hα1 hα i r hx,
    inCyclicRankArc_iff_exists_offset, testCellCount_eq_cyclicRankDist N hα0 hα1 hα i]

theorem testCellCount_pos (N : ℕ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hα : Irrational α) (i : Fin (N - 1)) :
    0 < testCellCount N α hα i := by
  rw [testCellCount_eq_cyclicRankDist N hα0 hα1 hα i]
  exact cyclicRankDist_pos_of_ne (testStartRank_ne_testEndRank N hα i)

theorem testCellCount_lt (N : ℕ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hα : Irrational α) (i : Fin (N - 1)) :
    testCellCount N α hα i < N := by
  rw [testCellCount_eq_cyclicRankDist N hα0 hα1 hα i]
  exact cyclicRankDist_lt _ _

/-- First equality of Equation (5): the actual count of cells on which bit `i` equals `1`
is the sum `∑_{j=0}^{N-1} (⌊(i + 1 - j)α⌋ - ⌊(i - j)α⌋)`. -/
theorem testCellCount_eq_sum_floor_sub (N : ℕ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hα : Irrational α) (i : Fin (N - 1)) :
    (testCellCount N α hα i : ℤ) =
      ∑ j ∈ Finset.range N,
        (⌊((i.val : ℝ) + 1 - (j : ℝ)) * α⌋ - ⌊((i.val : ℝ) - (j : ℝ)) * α⌋) := by
  unfold testCellCount
  have h1 :
      ((Finset.univ.filter (fun r : Fin N => cellWord N α hα r i = 1)).card : ℤ) =
      ∑ r : Fin N, cellWord N α hα r i := by
    calc
      ((Finset.univ.filter (fun r : Fin N => cellWord N α hα r i = 1)).card : ℤ)
          = ∑ _r ∈ Finset.univ.filter (fun r : Fin N => cellWord N α hα r i = 1), (1 : ℤ) := by
              symm
              rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = ∑ r : Fin N, (if cellWord N α hα r i = 1 then (1 : ℤ) else 0) := by
              rw [Finset.sum_filter]
      _ = ∑ r : Fin N, cellWord N α hα r i := by
              refine Finset.sum_congr rfl ?_
              intro r _
              rcases wordBit_eq_zero_or_one hα0 hα1 i.val (sortedCut N α hα r) with h0 | h1
              · change (if wordBit α i.val (sortedCut N α hα r) = 1 then (1 : ℤ) else 0) =
                  wordBit α i.val (sortedCut N α hα r)
                rw [h0]
                norm_num
              · change (if wordBit α i.val (sortedCut N α hα r) = 1 then (1 : ℤ) else 0) =
                  wordBit α i.val (sortedCut N α hα r)
                rw [h1]
                norm_num
  have h2 :
      (∑ r : Fin N, cellWord N α hα r i) =
      ∑ j : Fin N, wordBit α i.val (cutPoint α j.val) :=
    Equiv.sum_comp (rankEquiv N α hα).symm (fun j : Fin N => wordBit α i.val (cutPoint α j.val))
  have h3 :
      (∑ j : Fin N, wordBit α i.val (cutPoint α j.val)) =
      ∑ j ∈ Finset.range N, wordBit α i.val (cutPoint α j) :=
    Fin.sum_univ_eq_sum_range (fun j => wordBit α i.val (cutPoint α j)) N
  rw [h1, h2, h3]
  refine Finset.sum_congr rfl ?_
  intro j _
  exact wordBit_cutPoint α i.val j

/-- Equation (5) (telescoping rank-length identity):
`d_i = ⌊(i + 1)α⌋ - ⌊(i - N + 1)α⌋`. -/
theorem testCellCount_eq_floor_sub (N : ℕ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hα : Irrational α) (i : Fin (N - 1)) :
    (testCellCount N α hα i : ℤ) =
      ⌊((i.val : ℝ) + 1) * α⌋ - ⌊((i.val : ℝ) - (N : ℝ) + 1) * α⌋ := by
  rw [testCellCount_eq_sum_floor_sub N hα0 hα1 hα i]
  let g : ℕ → ℤ := fun k => ⌊((i.val : ℝ) + 1 - (k : ℝ)) * α⌋
  have hterm :
      (∑ j ∈ Finset.range N,
        (⌊((i.val : ℝ) + 1 - (j : ℝ)) * α⌋ - ⌊((i.val : ℝ) - (j : ℝ)) * α⌋)) =
      ∑ j ∈ Finset.range N, (g j - g (j + 1)) := by
    refine Finset.sum_congr rfl ?_
    intro j _
    simp only [g]
    have harg : ((i.val : ℝ) + 1 - ((j + 1 : ℕ) : ℝ)) * α = ((i.val : ℝ) - (j : ℝ)) * α := by
      push_cast
      ring
    rw [harg]
  rw [hterm, Finset.sum_range_sub' g N]
  simp only [g]
  have h0 : ((i.val : ℝ) + 1 - ((0 : ℕ) : ℝ)) * α = ((i.val : ℝ) + 1) * α := by
    simp
  have hN : ((i.val : ℝ) + 1 - (N : ℝ)) * α = ((i.val : ℝ) - (N : ℝ) + 1) * α := by
    ring
  rw [h0, hN]

/-- Rank length `d_i` lies in `{⌊Nα⌋, ⌊Nα⌋ + 1}` (as integers). -/
theorem testCellCount_mem_intFloor_pair (N : ℕ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hα : Irrational α) (i : Fin (N - 1)) :
    (testCellCount N α hα i : ℤ) = ⌊(N : ℝ) * α⌋ ∨
    (testCellCount N α hα i : ℤ) = ⌊(N : ℝ) * α⌋ + 1 := by
  rw [testCellCount_eq_floor_sub N hα0 hα1 hα i]
  have hsplit : ((i.val : ℝ) + 1) * α =
      ((i.val : ℝ) - (N : ℝ) + 1) * α + (N : ℝ) * α := by
    ring
  rw [hsplit]
  exact floor_add_sub_floor_mem (((i.val : ℝ) - (N : ℝ) + 1) * α) ((N : ℝ) * α)

/-- Rank length `d_i` lies in `{⌊Nα⌋₊, ⌊Nα⌋₊ + 1}` (as natural numbers). -/
theorem testCellCount_mem_natFloor_pair (N : ℕ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hα : Irrational α) (i : Fin (N - 1)) :
    testCellCount N α hα i = ⌊(N : ℝ) * α⌋₊ ∨
    testCellCount N α hα i = ⌊(N : ℝ) * α⌋₊ + 1 := by
  have hnonneg : 0 ≤ (N : ℝ) * α := mul_nonneg (Nat.cast_nonneg N) (le_of_lt hα0)
  have hfl : (⌊(N : ℝ) * α⌋₊ : ℤ) = ⌊(N : ℝ) * α⌋ := Int.natCast_floor_eq_floor hnonneg
  rcases testCellCount_mem_intFloor_pair N hα0 hα1 hα i with h1 | h2
  · left
    rw [← hfl] at h1
    omega
  · right
    rw [← hfl] at h2
    omega

/-! ## Section 7: Start Ranks Cover All Ranks Except Zero; All Boundaries Are Endpoints -/

theorem testStartRank_ne_zero {N : ℕ} (hN : 0 < N) {α : ℝ} (hα : Irrational α)
    (i : Fin (N - 1)) : testStartRank N α i ≠ ⟨0, hN⟩ := by
  intro h
  rw [← rank_zero hN α] at h
  have hinj := rank_injective N hα h
  have hval := congrArg Fin.val hinj
  dsimp at hval
  omega

theorem testStartRank_injective (N : ℕ) {α : ℝ} (hα : Irrational α) :
    Function.Injective (testStartRank N α) := by
  intro i j h
  have hinj := rank_injective N hα h
  have hval := congrArg Fin.val hinj
  dsimp at hval
  exact Fin.ext (by omega)

theorem testStartRank_surj_nonzero {N : ℕ} (hN : 0 < N) {α : ℝ} (hα : Irrational α)
    (r : Fin N) (hr : r ≠ ⟨0, hN⟩) :
    ∃ i : Fin (N - 1), testStartRank N α i = r := by
  let j : Fin N := (rankEquiv N α hα).symm r
  have hjne : j ≠ ⟨0, hN⟩ := by
    intro hj0
    apply hr
    calc
      r = (rankEquiv N α hα) j := ((rankEquiv N α hα).apply_symm_apply r).symm
      _ = rank N α ⟨0, hN⟩ := by rw [hj0]; rfl
      _ = ⟨0, hN⟩ := rank_zero hN α
  have hjpos : 0 < j.val := by
    by_contra h0
    apply hjne
    exact Fin.ext (by change j.val = 0; omega)
  have hjlt : j.val < N := j.isLt
  have hiLt : j.val - 1 < N - 1 := by omega
  refine ⟨⟨j.val - 1, hiLt⟩, ?_⟩
  unfold testStartRank
  dsimp only
  have hidx : (⟨(j.val - 1) + 1, by omega⟩ : Fin N) = j :=
    Fin.ext (by change (j.val - 1) + 1 = j.val; omega)
  rw [hidx]
  exact (rankEquiv N α hα).apply_symm_apply r

theorem mem_range_testStartRank_iff {N : ℕ} (hN : 0 < N) {α : ℝ} (hα : Irrational α)
    (r : Fin N) :
    (∃ i : Fin (N - 1), testStartRank N α i = r) ↔ r ≠ ⟨0, hN⟩ := by
  constructor
  · rintro ⟨i, rfl⟩
    exact testStartRank_ne_zero hN hα i
  · exact testStartRank_surj_nonzero hN hα r

theorem testEndRank_zero {N : ℕ} (hN : 2 ≤ N) (α : ℝ) :
    testEndRank N α ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
  rank_zero (by omega) α

theorem mem_range_testEndRank_iff {N : ℕ} (hN : 0 < N) {α : ℝ} (hα : Irrational α)
    (r : Fin N) :
    (∃ i : Fin (N - 1), testEndRank N α i = r) ↔ r ≠ rank N α ⟨N - 1, by omega⟩ := by
  constructor
  · rintro ⟨i, rfl⟩ heq
    have hinj := rank_injective N hα heq
    have hval := congrArg Fin.val hinj
    dsimp at hval
    have := i.isLt
    omega
  · intro hr
    let j : Fin N := (rankEquiv N α hα).symm r
    have hjne : j ≠ ⟨N - 1, by omega⟩ := by
      intro hjlast
      apply hr
      calc
        r = (rankEquiv N α hα) j := ((rankEquiv N α hα).apply_symm_apply r).symm
        _ = rank N α ⟨N - 1, by omega⟩ := by rw [hjlast]; rfl
    have hjlt_N : j.val < N := j.isLt
    have hjlt : j.val < N - 1 := by
      by_contra hnot
      apply hjne
      exact Fin.ext (by change j.val = N - 1; omega)
    refine ⟨⟨j.val, hjlt⟩, ?_⟩
    unfold testEndRank
    dsimp only
    have hidx : (⟨j.val, by omega⟩ : Fin N) = j := Fin.ext rfl
    rw [hidx]
    exact (rankEquiv N α hα).apply_symm_apply r

/-- Every boundary rank `r : Fin N`, including rank `0` (corresponding to `t_0 = 0`),
is an endpoint (start or end) of some test `i : Fin (N - 1)`. -/
theorem exists_test_endpoint {N : ℕ} (hN : 2 ≤ N) {α : ℝ} (hα : Irrational α)
    (r : Fin N) :
    ∃ i : Fin (N - 1), testStartRank N α i = r ∨ testEndRank N α i = r := by
  by_cases hr0 : r = ⟨0, by omega⟩
  · refine ⟨⟨0, by omega⟩, Or.inr ?_⟩
    rw [testEndRank_zero hN α, hr0]
  · rcases testStartRank_surj_nonzero (by omega) hα r hr0 with ⟨i, hi⟩
    exact ⟨i, Or.inl hi⟩

/-! ## Section 8: Half-Circle Separation, Single Change on Runs, Covering, and Reduction -/

theorem two_mul_natFloor_lt {N : ℕ} (hN : 0 < N) {α : ℝ} (hα0 : 0 < α) (hαhalf : α < 1 / 2) :
    2 * ⌊(N : ℝ) * α⌋₊ < N := by
  have hnonneg : 0 ≤ (N : ℝ) * α := mul_nonneg (Nat.cast_nonneg N) (le_of_lt hα0)
  have hle : (⌊(N : ℝ) * α⌋₊ : ℝ) ≤ (N : ℝ) * α := Nat.floor_le hnonneg
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hstrict : ((2 * ⌊(N : ℝ) * α⌋₊ : ℕ) : ℝ) < (N : ℝ) := by
    push_cast
    nlinarith
  exact Nat.cast_lt.mp hstrict

/-- For `0 < α < 1 / 2`, both the yes-arc length `d_i` and its complement `N - d_i`
are at least `a = ⌊Nα⌋₊`, so the endpoints of test `i` are at least `a` ranks apart
in either cyclic direction. -/
theorem natFloor_le_testCellCount_and_compl {N : ℕ} (hN : 0 < N) {α : ℝ}
    (hα0 : 0 < α) (hαhalf : α < 1 / 2) (hα : Irrational α) (i : Fin (N - 1)) :
    ⌊(N : ℝ) * α⌋₊ ≤ testCellCount N α hα i ∧
    ⌊(N : ℝ) * α⌋₊ ≤ N - testCellCount N α hα i ∧
    ⌊(N : ℝ) * α⌋₊ ≤ cyclicRankDist (testStartRank N α i) (testEndRank N α i) ∧
    ⌊(N : ℝ) * α⌋₊ ≤ cyclicRankDist (testEndRank N α i) (testStartRank N α i) := by
  have hα1 : α < 1 := by linarith
  have hpair := testCellCount_mem_natFloor_pair N hα0 hα1 hα i
  have h2a := two_mul_natFloor_lt hN hα0 hαhalf
  have hd_eq := testCellCount_eq_cyclicRankDist N hα0 hα1 hα i
  have hsymm := cyclicRankDist_add_symm (testStartRank_ne_testEndRank N hα i)
  have hlo : ⌊(N : ℝ) * α⌋₊ ≤ testCellCount N α hα i := by
    rcases hpair with h | h <;> omega
  have hhi : testCellCount N α hα i ≤ ⌊(N : ℝ) * α⌋₊ + 1 := by
    rcases hpair with h | h <;> omega
  refine ⟨hlo, by omega, by omega, by omega⟩

/-- A step from rank `r` to `(r + 1) mod N` changes membership in the cyclic arc `[s, e)`
iff the landing rank `(r + 1) mod N` is one of the two endpoints `s` or `e`. -/
theorem inCyclicRankArc_change_iff_endpoint {N : ℕ} (hN : 0 < N) {s e : Fin N}
    (hne : s ≠ e) (r : Fin N) :
    (inCyclicRankArc s e r ↔ ¬ inCyclicRankArc s e ⟨(r.val + 1) % N, Nat.mod_lt _ hN⟩) ↔
      (⟨(r.val + 1) % N, Nat.mod_lt _ hN⟩ : Fin N) = s ∨
      (⟨(r.val + 1) % N, Nat.mod_lt _ hN⟩ : Fin N) = e := by
  let r' : Fin N := ⟨(r.val + 1) % N, Nat.mod_lt _ hN⟩
  have hd_pos : 0 < cyclicRankDist s e := cyclicRankDist_pos_of_ne hne
  have hd_lt : cyclicRankDist s e < N := cyclicRankDist_lt s e
  have h1lt : 1 < N := by omega
  change (inCyclicRankArc s e r ↔ ¬ inCyclicRankArc s e r') ↔ r' = s ∨ r' = e
  constructor
  · intro hchg
    by_cases hr : inCyclicRankArc s e r
    · have hr'_not : ¬ inCyclicRankArc s e r' := hchg.mp hr
      rcases (inCyclicRankArc_iff_exists_offset s e r).mp hr with ⟨k, hk, hrk⟩
      have hr'val : r'.val = (s.val + (k + 1)) % N := by
        change (r.val + 1) % N = (s.val + (k + 1)) % N
        rw [hrk, Nat.mod_add_mod, add_assoc]
      by_cases hk1 : k + 1 < cyclicRankDist s e
      · exact False.elim (hr'_not
          ((inCyclicRankArc_iff_exists_offset s e r').mpr ⟨k + 1, hk1, hr'val⟩))
      · have hkeq : k + 1 = cyclicRankDist s e := by omega
        right
        apply Fin.ext
        rw [hr'val, hkeq, add_cyclicRankDist_mod]
    · have hr'_in : inCyclicRankArc s e r' := by
        by_contra hnot
        exact hr (hchg.mpr hnot)
      rcases (inCyclicRankArc_iff_exists_offset s e r').mp hr'_in with ⟨k, hk, hr'k⟩
      by_cases hk0 : k = 0
      · left
        apply Fin.ext
        rw [hr'k, hk0, add_zero, Nat.mod_eq_of_lt s.isLt]
      · have hrval : r.val = (s.val + (k - 1)) % N := by
          have hstep : (r.val + 1) % N = (s.val + k) % N := hr'k
          have hadd : ((s.val + (k - 1)) % N + 1) % N = (s.val + k) % N := by
            rw [Nat.mod_add_mod, add_assoc]
            have : k - 1 + 1 = k := by omega
            rw [this]
          have heq1 : (r.val + 1) % N = ((s.val + (k - 1)) % N + 1) % N := by
            rw [hstep, hadd]
          have heq2 : (1 + r.val) % N = (1 + (s.val + (k - 1)) % N) % N := by
            rw [add_comm 1 r.val, add_comm 1 ((s.val + (k - 1)) % N)]
            exact heq1
          exact mod_offset_inj ⟨1, h1lt⟩ r.isLt (Nat.mod_lt _ hN) heq2
        exact False.elim (hr
          ((inCyclicRankArc_iff_exists_offset s e r).mpr ⟨k - 1, by omega, hrval⟩))
  · rintro (hr's | hr'e)
    · have hr'_in : inCyclicRankArc s e r' := by
        rw [hr's, inCyclicRankArc_iff_exists_offset]
        exact ⟨0, hd_pos, by rw [add_zero, Nat.mod_eq_of_lt s.isLt]⟩
      have hr_not : ¬ inCyclicRankArc s e r := by
        intro hr_in
        rcases (inCyclicRankArc_iff_exists_offset s e r).mp hr_in with ⟨k, hk, hrk⟩
        have hEq : (s.val + (k + 1)) % N = (s.val + 0) % N := by
          have h1 : (r.val + 1) % N = s.val := congrArg Fin.val hr's
          rw [hrk, Nat.mod_add_mod, add_assoc] at h1
          rw [h1, add_zero, Nat.mod_eq_of_lt s.isLt]
        have hk1 : k + 1 < N := by omega
        have := mod_offset_inj s hk1 hN hEq
        omega
      exact ⟨fun h => False.elim (hr_not h), fun h => False.elim (h hr'_in)⟩
    · have hr'_not : ¬ inCyclicRankArc s e r' := by
        intro hr'_in
        rw [hr'e, inCyclicRankArc_iff_exists_offset] at hr'_in
        rcases hr'_in with ⟨k, hk, hek⟩
        have hEq : (s.val + k) % N = (s.val + cyclicRankDist s e) % N := by
          rw [add_cyclicRankDist_mod]
          exact hek.symm
        have := mod_offset_inj s (lt_trans hk hd_lt) hd_lt hEq
        omega
      have hr_in : inCyclicRankArc s e r := by
        rw [inCyclicRankArc_iff_exists_offset]
        refine ⟨cyclicRankDist s e - 1, by omega, ?_⟩
        have hstep : (r.val + 1) % N = e.val := congrArg Fin.val hr'e
        have hadd : ((s.val + (cyclicRankDist s e - 1)) % N + 1) % N = e.val := by
          rw [Nat.mod_add_mod, add_assoc]
          have : cyclicRankDist s e - 1 + 1 = cyclicRankDist s e := by omega
          rw [this, add_cyclicRankDist_mod]
        have heq1 : (r.val + 1) % N = ((s.val + (cyclicRankDist s e - 1)) % N + 1) % N := by
          rw [hstep, hadd]
        have heq2 : (1 + r.val) % N = (1 + (s.val + (cyclicRankDist s e - 1)) % N) % N := by
          rw [add_comm 1 r.val, add_comm 1 ((s.val + (cyclicRankDist s e - 1)) % N)]
          exact heq1
        exact mod_offset_inj ⟨1, h1lt⟩ r.isLt (Nat.mod_lt _ hN) heq2
      exact ⟨fun _ => hr'_not, fun _ => hr_in⟩

theorem cellWord_step_ne_iff_endpoint {N : ℕ} (hN : 0 < N) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hα : Irrational α)
    (i : Fin (N - 1)) (r : Fin N) :
    cellWord N α hα r i ≠ cellWord N α hα ⟨(r.val + 1) % N, Nat.mod_lt _ hN⟩ i ↔
      (⟨(r.val + 1) % N, Nat.mod_lt _ hN⟩ : Fin N) = testStartRank N α i ∨
      (⟨(r.val + 1) % N, Nat.mod_lt _ hN⟩ : Fin N) = testEndRank N α i := by
  rw [← inCyclicRankArc_change_iff_endpoint hN (testStartRank_ne_testEndRank N hα i) r]
  set r' : Fin N := ⟨(r.val + 1) % N, Nat.mod_lt _ hN⟩
  rw [← cellWord_eq_one_iff_inCyclicRankArc N hα0 hα1 hα i r,
    ← cellWord_eq_one_iff_inCyclicRankArc N hα0 hα1 hα i r']
  rcases wordBit_eq_zero_or_one hα0 hα1 i.val (sortedCut N α hα r) with hr0 | hr1 <;>
  rcases wordBit_eq_zero_or_one hα0 hα1 i.val (sortedCut N α hα r') with hr'0 | hr'1
  · change (wordBit α i.val (sortedCut N α hα r) ≠ wordBit α i.val (sortedCut N α hα r')) ↔
      (wordBit α i.val (sortedCut N α hα r) = 1 ↔ ¬ wordBit α i.val (sortedCut N α hα r') = 1)
    rw [hr0, hr'0]
    simp
  · change (wordBit α i.val (sortedCut N α hα r) ≠ wordBit α i.val (sortedCut N α hα r')) ↔
      (wordBit α i.val (sortedCut N α hα r) = 1 ↔ ¬ wordBit α i.val (sortedCut N α hα r') = 1)
    rw [hr0, hr'1]
    simp
  · change (wordBit α i.val (sortedCut N α hα r) ≠ wordBit α i.val (sortedCut N α hα r')) ↔
      (wordBit α i.val (sortedCut N α hα r) = 1 ↔ ¬ wordBit α i.val (sortedCut N α hα r') = 1)
    rw [hr1, hr'0]
    simp
  · change (wordBit α i.val (sortedCut N α hα r) ≠ wordBit α i.val (sortedCut N α hα r')) ↔
      (wordBit α i.val (sortedCut N α hα r) = 1 ↔ ¬ wordBit α i.val (sortedCut N α hα r') = 1)
    rw [hr1, hr'1]
    simp

/-- On any cyclic run of length `L ≤ ⌊Nα⌋₊ + 1` (hence in particular on runs of length `≤ a`
and on yes-intervals of length `≤ a + 1`), every test `i` changes at most once. -/
theorem test_at_most_one_change_on_run {N : ℕ} (hN : 0 < N) {α : ℝ}
    (hα0 : 0 < α) (hαhalf : α < 1 / 2) (hα : Irrational α)
    (i : Fin (N - 1)) (r₀ : Fin N) (L : ℕ) (hL : L ≤ ⌊(N : ℝ) * α⌋₊ + 1)
    {m₁ m₂ : ℕ} (hm₁ : m₁ + 1 < L) (hm₂ : m₂ + 1 < L)
    (hchg₁ : cellWord N α hα ⟨(r₀.val + m₁) % N, Nat.mod_lt _ hN⟩ i ≠
      cellWord N α hα ⟨(r₀.val + (m₁ + 1)) % N, Nat.mod_lt _ hN⟩ i)
    (hchg₂ : cellWord N α hα ⟨(r₀.val + m₂) % N, Nat.mod_lt _ hN⟩ i ≠
      cellWord N α hα ⟨(r₀.val + (m₂ + 1)) % N, Nat.mod_lt _ hN⟩ i) :
    m₁ = m₂ := by
  have hα1 : α < 1 := by linarith
  set s : Fin N := testStartRank N α i
  set e : Fin N := testEndRank N α i
  have hsep := natFloor_le_testCellCount_and_compl hN hα0 hαhalf hα i
  have hse_ge : ⌊(N : ℝ) * α⌋₊ ≤ cyclicRankDist s e := hsep.2.2.1
  have hes_ge : ⌊(N : ℝ) * α⌋₊ ≤ cyclicRankDist e s := hsep.2.2.2
  have h2a := two_mul_natFloor_lt hN hα0 hαhalf
  have hend : ∀ m : ℕ,
      cellWord N α hα ⟨(r₀.val + m) % N, Nat.mod_lt _ hN⟩ i ≠
        cellWord N α hα ⟨(r₀.val + (m + 1)) % N, Nat.mod_lt _ hN⟩ i →
      (⟨(r₀.val + (m + 1)) % N, Nat.mod_lt _ hN⟩ : Fin N) = s ∨
      (⟨(r₀.val + (m + 1)) % N, Nat.mod_lt _ hN⟩ : Fin N) = e := by
    intro m hdiff
    let u : Fin N := ⟨(r₀.val + m) % N, Nat.mod_lt _ hN⟩
    have hu' : (⟨(u.val + 1) % N, Nat.mod_lt _ hN⟩ : Fin N) =
        ⟨(r₀.val + (m + 1)) % N, Nat.mod_lt _ hN⟩ := by
      apply Fin.ext
      change ((r₀.val + m) % N + 1) % N = (r₀.val + (m + 1)) % N
      rw [Nat.mod_add_mod, add_assoc]
    rw [← hu'] at hdiff ⊢
    exact (cellWord_step_ne_iff_endpoint hN hα0 hα1 hα i u).mp hdiff
  have haux : ∀ {a b : ℕ}, a < b → b + 1 < L →
      cellWord N α hα ⟨(r₀.val + a) % N, Nat.mod_lt _ hN⟩ i ≠
        cellWord N α hα ⟨(r₀.val + (a + 1)) % N, Nat.mod_lt _ hN⟩ i →
      cellWord N α hα ⟨(r₀.val + b) % N, Nat.mod_lt _ hN⟩ i ≠
        cellWord N α hα ⟨(r₀.val + (b + 1)) % N, Nat.mod_lt _ hN⟩ i → False := by
    intro a b hab hb ha hbv
    have hdiff_lt_a : b - a < ⌊(N : ℝ) * α⌋₊ := by omega
    have hdiff_lt_N : b - a < N := by omega
    have hpos : 0 < b - a := by omega
    have hstep : ((r₀.val + (a + 1)) % N + (b - a)) % N = (r₀.val + (b + 1)) % N := by
      rw [Nat.mod_add_mod]
      have : r₀.val + (a + 1) + (b - a) = r₀.val + (b + 1) := by omega
      rw [this]
    rcases hend a ha with haS | haE <;> rcases hend b hbv with hbS | hbE
    · have hEq : (s.val + (b - a)) % N = (s.val + 0) % N := by
        have h1 : s.val = (r₀.val + (a + 1)) % N := (congrArg Fin.val haS).symm
        have h2 : s.val = (r₀.val + (b + 1)) % N := (congrArg Fin.val hbS).symm
        calc
          (s.val + (b - a)) % N
              = ((r₀.val + (a + 1)) % N + (b - a)) % N := by rw [h1]
          _ = (r₀.val + (b + 1)) % N := hstep
          _ = s.val := h2.symm
          _ = (s.val + 0) % N := by rw [add_zero, Nat.mod_eq_of_lt s.isLt]
      have := mod_offset_inj s hdiff_lt_N hN hEq
      omega
    · have hEq : (s.val + (b - a)) % N = (s.val + cyclicRankDist s e) % N := by
        have h1 : s.val = (r₀.val + (a + 1)) % N := (congrArg Fin.val haS).symm
        have h2 : e.val = (r₀.val + (b + 1)) % N := (congrArg Fin.val hbE).symm
        rw [add_cyclicRankDist_mod, h1, hstep, ← h2]
      have := mod_offset_inj s hdiff_lt_N (cyclicRankDist_lt s e) hEq
      omega
    · have hEq : (e.val + (b - a)) % N = (e.val + cyclicRankDist e s) % N := by
        have h1 : e.val = (r₀.val + (a + 1)) % N := (congrArg Fin.val haE).symm
        have h2 : s.val = (r₀.val + (b + 1)) % N := (congrArg Fin.val hbS).symm
        rw [add_cyclicRankDist_mod, h1, hstep, ← h2]
      have := mod_offset_inj e hdiff_lt_N (cyclicRankDist_lt e s) hEq
      omega
    · have hEq : (e.val + (b - a)) % N = (e.val + 0) % N := by
        have h1 : e.val = (r₀.val + (a + 1)) % N := (congrArg Fin.val haE).symm
        have h2 : e.val = (r₀.val + (b + 1)) % N := (congrArg Fin.val hbE).symm
        calc
          (e.val + (b - a)) % N
              = ((r₀.val + (a + 1)) % N + (b - a)) % N := by rw [h1]
          _ = (r₀.val + (b + 1)) % N := hstep
          _ = e.val := h2.symm
          _ = (e.val + 0) % N := by rw [add_zero, Nat.mod_eq_of_lt e.isLt]
      have := mod_offset_inj e hdiff_lt_N hN hEq
      omega
  by_contra hne_m
  rcases lt_or_gt_of_ne hne_m with hlt | hgt
  · exact haux hlt hm₂ hchg₁ hchg₂
  · exact haux hgt hm₁ hchg₂ hchg₁

/-- Covering implies gap separation (from *What a gap costs*): if a batch `S` covers
every cell, then any two ranks `r₁, r₂` with identical answers on `S` lie inside a common
yes-interval of some `i₀ ∈ S` with no intervening cut from any `j ∈ S` between them. -/
theorem no_intervening_cut_of_covering {N : ℕ} (hN : 0 < N) {α : ℝ}
    (hα0 : 0 < α) (hαhalf : α < 1 / 2) (hα : Irrational α)
    (S : Finset (Fin (N - 1)))
    (hcov : ∀ r : Fin N, ∃ i ∈ S, cellWord N α hα r i = 1)
    {r₁ r₂ : Fin N} (heq : ∀ i ∈ S, cellWord N α hα r₁ i = cellWord N α hα r₂ i) :
    ∃ i₀ ∈ S, ∃ k₁ k₂ : ℕ,
      k₁ < testCellCount N α hα i₀ ∧
      k₂ < testCellCount N α hα i₀ ∧
      r₁.val = ((testStartRank N α i₀).val + k₁) % N ∧
      r₂.val = ((testStartRank N α i₀).val + k₂) % N ∧
      ∀ j ∈ S, ∀ t : ℕ, min k₁ k₂ < t → t ≤ max k₁ k₂ →
        (⟨((testStartRank N α i₀).val + t) % N, Nat.mod_lt _ hN⟩ : Fin N) ≠
          testStartRank N α j ∧
        (⟨((testStartRank N α i₀).val + t) % N, Nat.mod_lt _ hN⟩ : Fin N) ≠
          testEndRank N α j := by
  have hα1 : α < 1 := by linarith
  rcases hcov r₁ with ⟨i₀, hi₀S, hr₁i₀⟩
  have hr₂i₀ : cellWord N α hα r₂ i₀ = 1 := (heq i₀ hi₀S).symm.trans hr₁i₀
  rcases (wordBit_eq_one_iff_exists_offset N hα0 hα1 hα i₀ r₁ (sortedCut_mem_cell N hα r₁)).mp
      hr₁i₀ with ⟨k₁, hk₁, hr₁k⟩
  rcases (wordBit_eq_one_iff_exists_offset N hα0 hα1 hα i₀ r₂ (sortedCut_mem_cell N hα r₂)).mp
      hr₂i₀ with ⟨k₂, hk₂, hr₂k⟩
  refine ⟨i₀, hi₀S, k₁, k₂, hk₁, hk₂, hr₁k, hr₂k, ?_⟩
  intro j hjS t ht1 ht2
  set s₀ : Fin N := testStartRank N α i₀
  set L : ℕ := testCellCount N α hα i₀
  have hL : L ≤ ⌊(N : ℝ) * α⌋₊ + 1 := by
    rcases testCellCount_mem_natFloor_pair N hα0 hα1 hα i₀ with h | h <;> omega
  let f : ℕ → ℤ := fun m => cellWord N α hα ⟨(s₀.val + m) % N, Nat.mod_lt _ hN⟩ j
  have hf_eq : f (min k₁ k₂) = f (max k₁ k₂) := by
    have hfk₁ : f k₁ = cellWord N α hα r₁ j := by
      simp only [f]
      have : (⟨(s₀.val + k₁) % N, Nat.mod_lt _ hN⟩ : Fin N) = r₁ := Fin.ext hr₁k.symm
      rw [this]
    have hfk₂ : f k₂ = cellWord N α hα r₂ j := by
      simp only [f]
      have : (⟨(s₀.val + k₂) % N, Nat.mod_lt _ hN⟩ : Fin N) = r₂ := Fin.ext hr₂k.symm
      rw [this]
    rcases le_total k₁ k₂ with h12 | h21
    · rw [min_eq_left h12, max_eq_right h12, hfk₁, hfk₂, heq j hjS]
    · rw [min_eq_right h21, max_eq_left h21, hfk₁, hfk₂, (heq j hjS).symm]
  have hno_step : f (t - 1) = f t := by
    by_contra hdiff
    have ht_lt_L : t < L := by omega
    have hdiff' : f (t - 1) ≠ f ((t - 1) + 1) := by
      have : (t - 1) + 1 = t := by omega
      rw [this]
      exact hdiff
    have hleft : f (min k₁ k₂) = f (t - 1) := by
      apply const_on_interval_of_no_change (by omega)
      intro m hm1 hm2
      by_contra hmdiff
      have := test_at_most_one_change_on_run hN hα0 hαhalf hα j s₀ L hL
        (by omega) (by omega) hmdiff hdiff'
      omega
    have hright : f ((t - 1) + 1) = f (max k₁ k₂) := by
      apply const_on_interval_of_no_change (by omega)
      intro m hm1 hm2
      by_contra hmdiff
      have := test_at_most_one_change_on_run hN hα0 hαhalf hα j s₀ L hL
        (by omega) (by omega) hdiff' hmdiff
      omega
    exact hdiff' (hleft.symm.trans (hf_eq.trans hright.symm))
  let u : Fin N := ⟨(s₀.val + (t - 1)) % N, Nat.mod_lt _ hN⟩
  have hu' : (⟨(u.val + 1) % N, Nat.mod_lt _ hN⟩ : Fin N) =
      ⟨(s₀.val + t) % N, Nat.mod_lt _ hN⟩ := by
    apply Fin.ext
    change ((s₀.val + (t - 1)) % N + 1) % N = (s₀.val + t) % N
    rw [Nat.mod_add_mod, add_assoc]
    have : t - 1 + 1 = t := by omega
    rw [this]
  have hnot_ep : ¬ ((⟨(u.val + 1) % N, Nat.mod_lt _ hN⟩ : Fin N) = testStartRank N α j ∨
      (⟨(u.val + 1) % N, Nat.mod_lt _ hN⟩ : Fin N) = testEndRank N α j) := by
    intro hep
    have hne := (cellWord_step_ne_iff_endpoint hN hα0 hα1 hα j u).mpr hep
    rw [hu'] at hne
    exact hne hno_step
  rw [hu'] at hnot_ep
  exact ⟨fun hs => hnot_ep (Or.inl hs), fun he => hnot_ep (Or.inr he)⟩

/-- Rational-approximation error bound `|q d_i - p N| / q ≤ N |α - p / q| + 1`
used in the manuscript's `E / q ≤ N |α_N - p / q| + 1` estimate. -/
theorem testCellCount_approx_error (N : ℕ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hα : Irrational α)
    (i : Fin (N - 1)) (p : ℤ) {q : ℕ} (hq : 0 < q) :
    |(q : ℝ) * (testCellCount N α hα i : ℝ) - (p : ℝ) * (N : ℝ)| / (q : ℝ) ≤
      (N : ℝ) * |α - (p : ℝ) / (q : ℝ)| + 1 := by
  have hpair := testCellCount_mem_intFloor_pair N hα0 hα1 hα i
  have hdiff : |(testCellCount N α hα i : ℝ) - (N : ℝ) * α| ≤ 1 := by
    rw [abs_le]
    rcases hpair with h | h
    · have hR : (testCellCount N α hα i : ℝ) = (⌊(N : ℝ) * α⌋ : ℝ) := by
        simpa using congrArg (Int.cast : ℤ → ℝ) h
      rw [hR]
      constructor
      · linarith [Int.lt_floor_add_one ((N : ℝ) * α)]
      · linarith [Int.floor_le ((N : ℝ) * α)]
    · have hR : (testCellCount N α hα i : ℝ) = (⌊(N : ℝ) * α⌋ : ℝ) + 1 := by
        simpa using congrArg (Int.cast : ℤ → ℝ) h
      rw [hR]
      constructor
      · linarith [Int.lt_floor_add_one ((N : ℝ) * α)]
      · linarith [Int.floor_le ((N : ℝ) * α)]
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hqne : (q : ℝ) ≠ 0 := ne_of_gt hqpos
  have hqp : (p : ℝ) = (p : ℝ) / (q : ℝ) * (q : ℝ) := (div_eq_iff hqne).mp rfl
  have hdecomp :
      (q : ℝ) * (testCellCount N α hα i : ℝ) - (p : ℝ) * (N : ℝ) =
      (q : ℝ) * ((testCellCount N α hα i : ℝ) - (N : ℝ) * α) +
        (q : ℝ) * ((N : ℝ) * (α - (p : ℝ) / (q : ℝ))) := by
    calc
      (q : ℝ) * (testCellCount N α hα i : ℝ) - (p : ℝ) * (N : ℝ)
          = (q : ℝ) * (testCellCount N α hα i : ℝ) -
              ((p : ℝ) / (q : ℝ) * (q : ℝ)) * (N : ℝ) := by rw [← hqp]
      _ = (q : ℝ) * ((testCellCount N α hα i : ℝ) - (N : ℝ) * α) +
            (q : ℝ) * ((N : ℝ) * (α - (p : ℝ) / (q : ℝ))) := by ring
  set X : ℝ := |(q : ℝ) * (testCellCount N α hα i : ℝ) - (p : ℝ) * (N : ℝ)|
  have htri : X ≤ (q : ℝ) * ((N : ℝ) * |α - (p : ℝ) / (q : ℝ)| + 1) := by
    change |(q : ℝ) * (testCellCount N α hα i : ℝ) - (p : ℝ) * (N : ℝ)| ≤ _
    rw [hdecomp]
    calc
      |(q : ℝ) * ((testCellCount N α hα i : ℝ) - (N : ℝ) * α) +
          (q : ℝ) * ((N : ℝ) * (α - (p : ℝ) / (q : ℝ)))|
          ≤ |(q : ℝ) * ((testCellCount N α hα i : ℝ) - (N : ℝ) * α)| +
            |(q : ℝ) * ((N : ℝ) * (α - (p : ℝ) / (q : ℝ)))| := abs_add_le _ _
      _ = (q : ℝ) * |(testCellCount N α hα i : ℝ) - (N : ℝ) * α| +
            (q : ℝ) * ((N : ℝ) * |α - (p : ℝ) / (q : ℝ)|) := by
            have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos hqpos, abs_of_nonneg hN0]
      _ ≤ (q : ℝ) * 1 + (q : ℝ) * ((N : ℝ) * |α - (p : ℝ) / (q : ℝ)|) := by
            have hq1 : (q : ℝ) * |(testCellCount N α hα i : ℝ) - (N : ℝ) * α| ≤ (q : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left hdiff (le_of_lt hqpos)
            linarith
      _ = (q : ℝ) * ((N : ℝ) * |α - (p : ℝ) / (q : ℝ)| + 1) := by ring
  have hdiv : X = X / (q : ℝ) * (q : ℝ) := (div_eq_iff hqne).mp rfl
  have hle : X / (q : ℝ) * (q : ℝ) ≤ ((N : ℝ) * |α - (p : ℝ) / (q : ℝ)| + 1) * (q : ℝ) := by
    rw [← hdiv, mul_comm]
    exact htri
  exact le_of_mul_le_mul_right hle hqpos

/-- Exact batch-query reduction: for any set `S` of queried bit indices and intercepts
`x, y ∈ [0, 1)`, `x` and `y` produce identical answers on `S` iff their cell ranks agree
on membership in the cyclic rank arcs of `S`. -/
theorem batch_answers_eq_iff_rank_arcs {N : ℕ} (hN : 0 < N) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hα : Irrational α)
    (S : Finset (Fin (N - 1))) {x y : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    (∀ i ∈ S, rotationWord N α x i = rotationWord N α y i) ↔
      (∀ i ∈ S,
        inCyclicRankArc (testStartRank N α i) (testEndRank N α i) (cellOf hN hα x hx) ↔
        inCyclicRankArc (testStartRank N α i) (testEndRank N α i) (cellOf hN hα y hy)) := by
  have hxcell := mem_cellOf hN hα hx
  have hycell := mem_cellOf hN hα hy
  constructor
  · intro h i hi
    rw [← wordBit_eq_one_iff_inCyclicRankArc N hα0 hα1 hα i _ hxcell,
      ← wordBit_eq_one_iff_inCyclicRankArc N hα0 hα1 hα i _ hycell]
    have hbit : wordBit α i.val x = wordBit α i.val y := h i hi
    rw [hbit]
  · intro h i hi
    have hiff : wordBit α i.val x = 1 ↔ wordBit α i.val y = 1 := by
      rw [wordBit_eq_one_iff_inCyclicRankArc N hα0 hα1 hα i _ hxcell,
        wordBit_eq_one_iff_inCyclicRankArc N hα0 hα1 hα i _ hycell]
      exact h i hi
    rcases wordBit_eq_zero_or_one hα0 hα1 i.val x with hx0 | hx1 <;>
    rcases wordBit_eq_zero_or_one hα0 hα1 i.val y with hy0 | hy1
    · change wordBit α i.val x = wordBit α i.val y; rw [hx0, hy0]
    · exfalso; have := hiff.mpr hy1; rw [hx0] at this; omega
    · exfalso; have := hiff.mp hx1; rw [hy0] at this; omega
    · change wordBit α i.val x = wordBit α i.val y; rw [hx1, hy1]

/-- Bundled rotation-word reduction theorem under the manuscript's exact hypotheses
(`2 ≤ N`, `0 < α < 1 / 2`, `Irrational α`), assembling:
1. `t_0 = 0` at rank `0`,
2. `N` distinct nonempty pairwise-disjoint half-open cells partitioning `[0, 1)`,
3. exact word separation between cells (same word iff same cell rank),
4. cyclic rank-arc characterization of every test `i` with actual cell-count length `d_i`,
5. Equation (5) and `d_i ∈ {⌊Nα⌋₊, ⌊Nα⌋₊ + 1}` with `⌊Nα⌋₊ ≤ d_i` and `⌊Nα⌋₊ ≤ N - d_i`,
6. starts covering all ranks except `0` bijectively, and all ranks (including `0`) appearing
   as test endpoints. -/
theorem rotation_word_rank_reduction {N : ℕ} (hN : 2 ≤ N) {α : ℝ}
    (hα0 : 0 < α) (hαhalf : α < 1 / 2) (hα : Irrational α) :
    let hNpos : 0 < N := by omega
    cutPoint α 0 = 0 ∧
    rank N α ⟨0, hNpos⟩ = ⟨0, hNpos⟩ ∧
    Function.Injective (cell N α hα) ∧
    (∀ r : Fin N, (cell N α hα r).Nonempty) ∧
    Pairwise (fun r₁ r₂ : Fin N => Disjoint (cell N α hα r₁) (cell N α hα r₂)) ∧
    (⋃ r : Fin N, cell N α hα r) = Set.Ico (0 : ℝ) 1 ∧
    (∀ {x y : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (hy : y ∈ Set.Ico (0 : ℝ) 1),
      rotationWord N α x = rotationWord N α y ↔
        cellOf hNpos hα x hx = cellOf hNpos hα y hy) ∧
    (∀ (i : Fin (N - 1)) (r : Fin N) {x : ℝ}, x ∈ cell N α hα r →
      (wordBit α i.val x = 1 ↔
        ∃ k : ℕ, k < testCellCount N α hα i ∧
          r.val = ((testStartRank N α i).val + k) % N)) ∧
    (∀ i : Fin (N - 1),
      (testCellCount N α hα i : ℤ) =
        ⌊((i.val : ℝ) + 1) * α⌋ - ⌊((i.val : ℝ) - (N : ℝ) + 1) * α⌋ ∧
      (testCellCount N α hα i = ⌊(N : ℝ) * α⌋₊ ∨
        testCellCount N α hα i = ⌊(N : ℝ) * α⌋₊ + 1) ∧
      ⌊(N : ℝ) * α⌋₊ ≤ testCellCount N α hα i ∧
      ⌊(N : ℝ) * α⌋₊ ≤ N - testCellCount N α hα i) ∧
    (Function.Injective (testStartRank N α) ∧
      ∀ r : Fin N, (∃ i : Fin (N - 1), testStartRank N α i = r) ↔ r ≠ ⟨0, hNpos⟩) ∧
    (∀ r : Fin N, ∃ i : Fin (N - 1), testStartRank N α i = r ∨ testEndRank N α i = r) := by
  intro hNpos
  have hα1 : α < 1 := by linarith
  refine ⟨cutPoint_zero α,
    rank_zero hNpos α,
    cell_injective N hα,
    cell_nonempty N hα,
    cell_pairwise_disjoint N hα,
    iUnion_cell_eq_Ico hNpos hα,
    fun hx hy => rotationWord_eq_iff_cellOf_eq hNpos hα hx hy,
    fun i r {_x} hx => wordBit_eq_one_iff_exists_offset N hα0 hα1 hα i r hx,
    fun i =>
      let hsep := natFloor_le_testCellCount_and_compl hNpos hα0 hαhalf hα i
      ⟨testCellCount_eq_floor_sub N hα0 hα1 hα i,
        testCellCount_mem_natFloor_pair N hα0 hα1 hα i,
        hsep.1, hsep.2.1⟩,
    ⟨testStartRank_injective N hα, mem_range_testStartRank_iff hNpos hα⟩,
    exists_test_endpoint hN hα⟩

end RotationRanks

end

end Papers.circle_search
