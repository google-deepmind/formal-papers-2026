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

public import Mathlib

/-!
# RotationRanks1

Part of the Lean 4 formalization of `other/circle-search` (Hexagon `2612.05288v1`).
-/

namespace Papers.circle_search

@[expose] public section

namespace RotationRanks

/-! ## Section 1: Elementary Floor, Sum, and Modular Helpers -/

lemma fract_eq_sub_floor (a : ℝ) : Int.fract a = a - (⌊a⌋ : ℝ) := rfl

lemma floor_add_int (a : ℝ) (z : ℤ) : ⌊a + (z : ℝ)⌋ = ⌊a⌋ + z := by
  rw [Int.floor_eq_iff]
  push_cast
  constructor
  · linarith [Int.floor_le a]
  · linarith [Int.lt_floor_add_one a]

lemma floor_sub_int (a : ℝ) (z : ℤ) : ⌊a - (z : ℝ)⌋ = ⌊a⌋ - z := by
  rw [Int.floor_eq_iff]
  push_cast
  constructor
  · linarith [Int.floor_le a]
  · linarith [Int.lt_floor_add_one a]

lemma floor_eq_zero_of_mem_Ico {a : ℝ} (h0 : 0 ≤ a) (h1 : a < 1) : ⌊a⌋ = 0 := by
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> linarith

lemma floor_eq_neg_one_of_mem_Ico {a : ℝ} (h0 : -1 ≤ a) (h1 : a < 0) : ⌊a⌋ = -1 := by
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> linarith

lemma floor_eq_one_of_mem_Ico {a : ℝ} (h0 : 1 ≤ a) (h1 : a < 2) : ⌊a⌋ = 1 := by
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> linarith

lemma floor_add_sub_floor_mem (a b : ℝ) :
    ⌊a + b⌋ - ⌊a⌋ = ⌊b⌋ ∨ ⌊a + b⌋ - ⌊a⌋ = ⌊b⌋ + 1 := by
  have hlo : ⌊a⌋ + ⌊b⌋ ≤ ⌊a + b⌋ := by
    rw [Int.le_floor]
    push_cast
    linarith [Int.floor_le a, Int.floor_le b]
  have hhi : ⌊a + b⌋ < ⌊a⌋ + ⌊b⌋ + 2 := by
    rw [Int.floor_lt]
    push_cast
    linarith [Int.lt_floor_add_one a, Int.lt_floor_add_one b]
  omega

lemma natFloor_cast_eq_intFloor {a : ℝ} (ha : 0 ≤ a) : (⌊a⌋₊ : ℤ) = ⌊a⌋ := by
  symm
  rw [Int.floor_eq_iff]
  push_cast
  exact ⟨Nat.floor_le ha, Nat.lt_floor_add_one a⟩

lemma sum_range_sub_succ (f : ℕ → ℤ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (f (i + 1) - f i)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

lemma sum_range_sub_pred (g : ℕ → ℤ) (n : ℕ) :
    (∑ j ∈ Finset.range n, (g j - g (j + 1))) = g 0 - g n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

lemma sum_fin_eq_sum_range (N : ℕ) (f : ℕ → ℤ) :
    (∑ j : Fin N, f j.val) = ∑ j ∈ Finset.range N, f j := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Finset.sum_range_succ]
    have h1 : (∑ j : Fin n, f (j.castSucc).val) = ∑ j : Fin n, f j.val := rfl
    have h2 : f (Fin.last n).val = f n := rfl
    rw [h1, h2, ih]

lemma mod_eq_sub_of_ge_of_lt_two_mul {N a : ℕ} (hge : N ≤ a) (hlt : a < 2 * N) :
    a % N = a - N := by
  rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]

lemma const_on_interval_of_no_change {f : ℕ → ℤ} {a b : ℕ} (hab : a ≤ b)
    (hno : ∀ t : ℕ, a ≤ t → t < b → f t = f (t + 1)) : f a = f b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    rw [ha]
  | succ k ih =>
    by_cases h : a ≤ k
    · rw [ih h (fun t ht1 ht2 => hno t ht1 (by omega)), hno k h (by omega)]
    · have ha : a = k + 1 := by omega
      rw [ha]

/-! ## Section 2: Manuscript Definitions — Equation (1) and Cut Points `t_i` -/

/-- The `i`-th height-change bit `w_i(x) = ⌊x + (i + 1)α⌋ - ⌊x + iα⌋` from Eq. (1). -/
noncomputable def wordBit (α : ℝ) (i : ℕ) (x : ℝ) : ℤ :=
  ⌊x + ((i + 1 : ℕ) : ℝ) * α⌋ - ⌊x + (i : ℝ) * α⌋

/-- The full length-`(N - 1)` rotation word `(w_0(x), …, w_{N-2}(x))`. -/
noncomputable def rotationWord (N : ℕ) (α : ℝ) (x : ℝ) : Fin (N - 1) → ℤ :=
  fun i => wordBit α i.val x

/-- The `i`-th cut point `t_i = {-iα}` on `[0, 1)`, including `t_0 = 0`. -/
noncomputable def cutPoint (α : ℝ) (i : ℕ) : ℝ :=
  Int.fract (-(i : ℝ) * α)

/-- Half-open cyclic interval `[a, b)` in `[0, 1)`: ordinary `[a, b)` when `a ≤ b`,
and `[a, 1) ∪ [0, b)` when `b < a`. -/
noncomputable def cyclicIco (a b : ℝ) : Set ℝ :=
  if a ≤ b then Set.Ico a b else Set.Ico a 1 ∪ Set.Ico 0 b

theorem cutPoint_zero (α : ℝ) : cutPoint α 0 = 0 := by
  rw [cutPoint, fract_eq_sub_floor]
  have h0 : -((0 : ℕ) : ℝ) * α = 0 := by simp
  rw [h0, floor_eq_zero_of_mem_Ico (le_refl (0 : ℝ)) (by norm_num)]
  norm_num

theorem cutPoint_mem_Ico (α : ℝ) (i : ℕ) : cutPoint α i ∈ Set.Ico (0 : ℝ) 1 := by
  rw [cutPoint, fract_eq_sub_floor]
  constructor
  · linarith [Int.floor_le (-(i : ℝ) * α)]
  · linarith [Int.lt_floor_add_one (-(i : ℝ) * α)]

theorem cutPoint_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : cutPoint α 1 = 1 - α := by
  rw [cutPoint, fract_eq_sub_floor]
  have h1 : -((1 : ℕ) : ℝ) * α = -α := by simp
  rw [h1, floor_eq_neg_one_of_mem_Ico (by linarith) (by linarith)]
  push_cast
  ring

theorem cutPoint_injective {α : ℝ} (hα : Irrational α) : Function.Injective (cutPoint α) := by
  intro i j hij
  by_contra hne
  rw [cutPoint, cutPoint, fract_eq_sub_floor, fract_eq_sub_floor] at hij
  set z₁ : ℤ := ⌊-(i : ℝ) * α⌋ - ⌊-(j : ℝ) * α⌋
  set z₂ : ℤ := (j : ℤ) - (i : ℤ)
  have hz₂ : z₂ ≠ 0 := by
    intro h0
    apply hne
    dsimp only [z₂] at h0
    omega
  have heq : (z₂ : ℝ) * α = (z₁ : ℝ) := by
    simp only [z₁, z₂]
    push_cast
    calc
      ((j : ℝ) - (i : ℝ)) * α
          = (-(i : ℝ) * α - (⌊-(i : ℝ) * α⌋ : ℝ)) -
            (-(j : ℝ) * α - (⌊-(j : ℝ) * α⌋ : ℝ)) +
            ((⌊-(i : ℝ) * α⌋ : ℝ) - (⌊-(j : ℝ) * α⌋ : ℝ)) := by ring
      _ = (⌊-(i : ℝ) * α⌋ : ℝ) - (⌊-(j : ℝ) * α⌋ : ℝ) := by rw [hij]; ring
  have hz₂R : (z₂ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hz₂
  have hrat : (((z₁ : ℚ) / (z₂ : ℚ) : ℚ) : ℝ) = α := by
    push_cast
    rw [div_eq_iff hz₂R, mul_comm]
    exact heq.symm
  exact hα ⟨(z₁ : ℚ) / (z₂ : ℚ), hrat⟩

theorem cutPoint_pos_of_ne_zero {α : ℝ} (hα : Irrational α) {i : ℕ} (hi : i ≠ 0) :
    0 < cutPoint α i := by
  have h0 : 0 ≤ cutPoint α i := (cutPoint_mem_Ico α i).1
  have hne : cutPoint α i ≠ 0 := by
    intro h
    have : cutPoint α i = cutPoint α 0 := by rw [h, cutPoint_zero]
    exact hi (cutPoint_injective hα this)
  exact lt_of_le_of_ne h0 hne.symm

theorem cutPoint_succ_of_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {i : ℕ}
    (h : α ≤ cutPoint α i) : cutPoint α (i + 1) = cutPoint α i - α := by
  have _ : α < 1 := hα1
  have hb1 : cutPoint α i < 1 := (cutPoint_mem_Ico α i).2
  have hstep : -((i + 1 : ℕ) : ℝ) * α = (cutPoint α i - α) + (⌊-(i : ℝ) * α⌋ : ℝ) := by
    rw [cutPoint, fract_eq_sub_floor]
    push_cast
    ring
  have hfl : ⌊cutPoint α i - α⌋ = 0 :=
    floor_eq_zero_of_mem_Ico (by linarith) (by linarith)
  rw [cutPoint, fract_eq_sub_floor, hstep, floor_add_int, hfl]
  push_cast
  ring

theorem cutPoint_succ_of_lt {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {i : ℕ}
    (h : cutPoint α i < α) : cutPoint α (i + 1) = cutPoint α i - α + 1 := by
  have _ : 0 < α := hα0
  have hb0 : 0 ≤ cutPoint α i := (cutPoint_mem_Ico α i).1
  have hstep : -((i + 1 : ℕ) : ℝ) * α = (cutPoint α i - α) + (⌊-(i : ℝ) * α⌋ : ℝ) := by
    rw [cutPoint, fract_eq_sub_floor]
    push_cast
    ring
  have hfl : ⌊cutPoint α i - α⌋ = -1 :=
    floor_eq_neg_one_of_mem_Ico (by linarith) (by linarith)
  rw [cutPoint, fract_eq_sub_floor, hstep, floor_add_int, hfl]
  push_cast
  ring

theorem cutPoint_succ_ne {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (i : ℕ) :
    cutPoint α (i + 1) ≠ cutPoint α i := by
  rcases le_or_gt α (cutPoint α i) with h | h
  · rw [cutPoint_succ_of_le hα0 hα1 h]
    linarith
  · rw [cutPoint_succ_of_lt hα0 hα1 h]
    linarith

/-! ## Section 3: Prefix Sums, Jump at `t_j`, and Cyclic-Interval Characterization -/

theorem sum_wordBit_eq_floor (α : ℝ) (j : ℕ) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    (∑ i ∈ Finset.range j, wordBit α i x) = ⌊x + (j : ℝ) * α⌋ := by
  have htel := sum_range_sub_succ (fun k : ℕ => ⌊x + (k : ℝ) * α⌋) j
  have h0 : ⌊x + ((0 : ℕ) : ℝ) * α⌋ = 0 := by
    have : x + ((0 : ℕ) : ℝ) * α = x := by simp
    rw [this]
    exact floor_eq_zero_of_mem_Ico hx.1 hx.2
  calc
    (∑ i ∈ Finset.range j, wordBit α i x)
        = ∑ i ∈ Finset.range j, (⌊x + ((i + 1 : ℕ) : ℝ) * α⌋ - ⌊x + (i : ℝ) * α⌋) := rfl
    _ = ⌊x + (j : ℝ) * α⌋ - ⌊x + ((0 : ℕ) : ℝ) * α⌋ := htel
    _ = ⌊x + (j : ℝ) * α⌋ := by rw [h0, sub_zero]

theorem floor_add_mul_eq (α : ℝ) (j : ℕ) (x : ℝ) :
    ⌊x + (j : ℝ) * α⌋ = ⌊x - cutPoint α j⌋ - ⌊-(j : ℝ) * α⌋ := by
  have h : x + (j : ℝ) * α = (x - cutPoint α j) - (⌊-(j : ℝ) * α⌋ : ℝ) := by
    rw [cutPoint, fract_eq_sub_floor]
    ring
  rw [h, floor_sub_int]

theorem floor_add_mul_of_lt (α : ℝ) (j : ℕ) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (hlt : x < cutPoint α j) :
    ⌊x + (j : ℝ) * α⌋ = -⌊-(j : ℝ) * α⌋ - 1 := by
  have ht1 : cutPoint α j < 1 := (cutPoint_mem_Ico α j).2
  rw [floor_add_mul_eq, floor_eq_neg_one_of_mem_Ico (by linarith [hx.1]) (by linarith)]
  ring

theorem floor_add_mul_of_le (α : ℝ) (j : ℕ) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (hle : cutPoint α j ≤ x) :
    ⌊x + (j : ℝ) * α⌋ = -⌊-(j : ℝ) * α⌋ := by
  have ht0 : 0 ≤ cutPoint α j := (cutPoint_mem_Ico α j).1
  rw [floor_add_mul_eq, floor_eq_zero_of_mem_Ico (by linarith) (by linarith [hx.2])]
  ring

theorem prefixSum_jump_at_cutPoint (α : ℝ) (j : ℕ) {x y : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (hy : y ∈ Set.Ico (0 : ℝ) 1)
    (hxlt : x < cutPoint α j) (hyle : cutPoint α j ≤ y) :
    (∑ i ∈ Finset.range j, wordBit α i y) = (∑ i ∈ Finset.range j, wordBit α i x) + 1 := by
  rw [sum_wordBit_eq_floor α j hy, sum_wordBit_eq_floor α j hx,
    floor_add_mul_of_le α j hy hyle, floor_add_mul_of_lt α j hx hxlt]
  ring

theorem wordBit_eq_floor_sub_cutPoint (α : ℝ) (i : ℕ) (x : ℝ) :
    wordBit α i x = ⌊x - cutPoint α i + α⌋ - ⌊x - cutPoint α i⌋ := by
  unfold wordBit
  have h1 : x + ((i + 1 : ℕ) : ℝ) * α =
      (x - cutPoint α i + α) - (⌊-(i : ℝ) * α⌋ : ℝ) := by
    rw [cutPoint, fract_eq_sub_floor]
    push_cast
    ring
  have h0 : x + (i : ℝ) * α = (x - cutPoint α i) - (⌊-(i : ℝ) * α⌋ : ℝ) := by
    rw [cutPoint, fract_eq_sub_floor]
    ring
  rw [h1, h0, floor_sub_int, floor_sub_int]
  ring

theorem wordBit_eq_zero_or_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (i : ℕ) (x : ℝ) :
    wordBit α i x = 0 ∨ wordBit α i x = 1 := by
  unfold wordBit
  have h : x + ((i + 1 : ℕ) : ℝ) * α = (x + (i : ℝ) * α) + α := by
    push_cast
    ring
  rw [h]
  have hfl : ⌊α⌋ = 0 := floor_eq_zero_of_mem_Ico (le_of_lt hα0) hα1
  have hmem := floor_add_sub_floor_mem (x + (i : ℝ) * α) α
  rw [hfl] at hmem
  simpa using hmem

theorem wordBit_eq_one_iff_mem_cyclicIco {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (i : ℕ) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    wordBit α i x = 1 ↔ x ∈ cyclicIco (cutPoint α (i + 1)) (cutPoint α i) := by
  rw [wordBit_eq_floor_sub_cutPoint α i x]
  set b : ℝ := cutPoint α i
  set a : ℝ := cutPoint α (i + 1)
  have hb0 : 0 ≤ b := (cutPoint_mem_Ico α i).1
  have hb1 : b < 1 := (cutPoint_mem_Ico α i).2
  have hx0 : 0 ≤ x := hx.1
  have hx1 : x < 1 := hx.2
  rcases le_or_gt α b with hba | hlt
  · have ha : a = b - α := cutPoint_succ_of_le hα0 hα1 hba
    have hab : a ≤ b := by linarith
    unfold cyclicIco
    rw [ite_eq_left hab]
    rcases lt_or_ge x b with hxb | hbx
    · have hfl0 : ⌊x - b⌋ = -1 := floor_eq_neg_one_of_mem_Ico (by linarith) (by linarith)
      rw [hfl0]
      rcases le_or_gt a x with hxa | hax
      · have hfl1 : ⌊x - b + α⌋ = 0 := floor_eq_zero_of_mem_Ico (by linarith) (by linarith)
        rw [hfl1]
        exact ⟨fun _ => ⟨hxa, hxb⟩, fun _ => by norm_num⟩
      · have hfl1 : ⌊x - b + α⌋ = -1 := floor_eq_neg_one_of_mem_Ico (by linarith) (by linarith)
        rw [hfl1]
        constructor
        · intro h; omega
        · intro hmem; exact False.elim (not_lt_of_ge hmem.1 hax)
    · have hfl0 : ⌊x - b⌋ = 0 := floor_eq_zero_of_mem_Ico (by linarith) (by linarith)
      have hfl1 : ⌊x - b + α⌋ = 0 := floor_eq_zero_of_mem_Ico (by linarith) (by linarith)
      rw [hfl0, hfl1]
      constructor
      · intro h; omega
      · intro hmem; exact False.elim (not_lt_of_ge hbx hmem.2)
  · have ha : a = b - α + 1 := cutPoint_succ_of_lt hα0 hα1 hlt
    have hnot : ¬ a ≤ b := not_le_of_gt (by linarith : b < a)
    unfold cyclicIco
    rw [ite_eq_right hnot]
    rcases lt_or_ge x b with hxb | hbx
    · have hfl0 : ⌊x - b⌋ = -1 := floor_eq_neg_one_of_mem_Ico (by linarith) (by linarith)
      have hfl1 : ⌊x - b + α⌋ = 0 := floor_eq_zero_of_mem_Ico (by linarith) (by linarith)
      rw [hfl0, hfl1]
      exact ⟨fun _ => Or.inr ⟨hx0, hxb⟩, fun _ => by norm_num⟩
    · have hfl0 : ⌊x - b⌋ = 0 := floor_eq_zero_of_mem_Ico (by linarith) (by linarith)
      rw [hfl0]
      rcases le_or_gt a x with hxa | hax
      · have hfl1 : ⌊x - b + α⌋ = 1 := floor_eq_one_of_mem_Ico (by linarith) (by linarith)
        rw [hfl1]
        exact ⟨fun _ => Or.inl ⟨hxa, hx1⟩, fun _ => by norm_num⟩
      · have hfl1 : ⌊x - b + α⌋ = 0 := floor_eq_zero_of_mem_Ico (by linarith) (by linarith)
        rw [hfl1]
        constructor
        · intro h; omega
        · intro hmem
          rcases hmem with h1 | h2
          · exact False.elim (not_lt_of_ge h1.1 hax)
          · exact False.elim (not_lt_of_ge hbx h2.2)

theorem cyclicIco_cutPoint_one_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    cyclicIco (cutPoint α 1) (cutPoint α 0) = Set.Ico (cutPoint α 1) 1 := by
  rw [cutPoint_one hα0 hα1, cutPoint_zero]
  unfold cyclicIco
  rw [ite_eq_right (not_le_of_gt (by linarith : (0 : ℝ) < 1 - α))]
  ext x
  simp only [Set.mem_union, Set.mem_Ico]
  constructor
  · intro h
    rcases h with h1 | h2
    · exact h1
    · linarith [h2.1, h2.2]
  · intro h
    exact Or.inl h

theorem wordBit_zero_eq_one_iff {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    wordBit α 0 x = 1 ↔ x ∈ Set.Ico (cutPoint α 1) 1 := by
  rw [wordBit_eq_one_iff_mem_cyclicIco hα0 hα1 0 hx, cyclicIco_cutPoint_one_zero hα0 hα1]

theorem wordBit_cutPoint (α : ℝ) (i j : ℕ) :
    wordBit α i (cutPoint α j) =
      ⌊((i : ℝ) + 1 - (j : ℝ)) * α⌋ - ⌊((i : ℝ) - (j : ℝ)) * α⌋ := by
  unfold wordBit
  have h1 : cutPoint α j + ((i + 1 : ℕ) : ℝ) * α =
      ((i : ℝ) + 1 - (j : ℝ)) * α - (⌊-(j : ℝ) * α⌋ : ℝ) := by
    rw [cutPoint, fract_eq_sub_floor]
    push_cast
    ring
  have h0 : cutPoint α j + (i : ℝ) * α =
      ((i : ℝ) - (j : ℝ)) * α - (⌊-(j : ℝ) * α⌋ : ℝ) := by
    rw [cutPoint, fract_eq_sub_floor]
    ring
  rw [h1, h0, floor_sub_int, floor_sub_int]
  ring

/-! ## Section 4: Ranks and the `N` Distinct Half-Open Cells (Including `t_0`) -/

open Classical in
/-- Auxiliary definition `rankFinset` in `RotationRanks1`. -/
noncomputable def rankFinset (N : ℕ) (α : ℝ) (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun j : Fin N => cutPoint α j.val < cutPoint α i.val)

lemma mem_rankFinset (N : ℕ) (α : ℝ) (i j : Fin N) :
    j ∈ rankFinset N α i ↔ cutPoint α j.val < cutPoint α i.val := by
  rw [rankFinset, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma card_rankFinset_lt (N : ℕ) (α : ℝ) (i : Fin N) :
    (rankFinset N α i).card < N := by
  have hss : rankFinset N α i ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ _, ?_⟩
    intro h
    have hi : i ∈ rankFinset N α i := by
      rw [h]
      exact Finset.mem_univ i
    rw [mem_rankFinset] at hi
    exact lt_irrefl _ hi
  have hlt : (rankFinset N α i).card < (Finset.univ : Finset (Fin N)).card :=
    Finset.card_lt_card hss
  rw [Finset.card_univ, Fintype.card_fin] at hlt
  exact hlt

/-- The rank of cut point `t_i` among `{t_0, …, t_{N-1}}`: the number of cut points
strictly smaller than `t_i`. -/
noncomputable def rank (N : ℕ) (α : ℝ) (i : Fin N) : Fin N :=
  ⟨(rankFinset N α i).card, card_rankFinset_lt N α i⟩

theorem rank_lt_of_cutPoint_lt (N : ℕ) (α : ℝ) {i j : Fin N}
    (hlt : cutPoint α i.val < cutPoint α j.val) :
    rank N α i < rank N α j := by
  rw [Fin.lt_def]
  change (rankFinset N α i).card < (rankFinset N α j).card
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro k hk
    rw [mem_rankFinset] at hk ⊢
    exact lt_trans hk hlt
  · intro heq
    have hi : i ∈ rankFinset N α j := (mem_rankFinset N α j i).mpr hlt
    rw [← heq, mem_rankFinset] at hi
    exact lt_irrefl _ hi

theorem rank_lt_rank_iff (N : ℕ) {α : ℝ} (hα : Irrational α) (i j : Fin N) :
    rank N α i < rank N α j ↔ cutPoint α i.val < cutPoint α j.val := by
  constructor
  · intro hlt
    rcases lt_trichotomy (cutPoint α i.val) (cutPoint α j.val) with h1 | h2 | h3
    · exact h1
    · have hij : i = j := Fin.ext (cutPoint_injective hα h2)
      subst hij
      exact False.elim (lt_irrefl _ hlt)
    · exact False.elim (lt_asymm hlt (rank_lt_of_cutPoint_lt N α h3))
  · exact rank_lt_of_cutPoint_lt N α

theorem rank_injective (N : ℕ) {α : ℝ} (hα : Irrational α) :
    Function.Injective (rank N α) := by
  intro i j hij
  rcases lt_trichotomy (cutPoint α i.val) (cutPoint α j.val) with h1 | h2 | h3
  · exact False.elim (ne_of_lt (rank_lt_of_cutPoint_lt N α h1) hij)
  · exact Fin.ext (cutPoint_injective hα h2)
  · exact False.elim (ne_of_gt (rank_lt_of_cutPoint_lt N α h3) hij)

theorem rank_bijective (N : ℕ) {α : ℝ} (hα : Irrational α) :
    Function.Bijective (rank N α) := by
  have hinj := rank_injective N hα
  refine ⟨hinj, ?_⟩
  have hcard : (Finset.univ.image (rank N α)).card = Fintype.card (Fin N) := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have himg : Finset.univ.image (rank N α) = Finset.univ :=
    Finset.eq_univ_of_card _ hcard
  intro r
  have hr : r ∈ Finset.univ.image (rank N α) := by
    rw [himg]
    exact Finset.mem_univ r
  rcases Finset.mem_image.mp hr with ⟨i, _, hi⟩
  exact ⟨i, hi⟩

/-- Rank bijection `Fin N ≃ Fin N` sending cut-point index `i` to its sorted rank. -/
noncomputable def rankEquiv (N : ℕ) (α : ℝ) (hα : Irrational α) : Fin N ≃ Fin N :=
  Equiv.ofBijective (rank N α) (rank_bijective N hα)

theorem rank_zero {N : ℕ} (hN : 0 < N) (α : ℝ) :
    rank N α ⟨0, hN⟩ = ⟨0, hN⟩ := by
  apply Fin.ext
  change (rankFinset N α ⟨0, hN⟩).card = 0
  by_contra hne
  have hpos : 0 < (rankFinset N α ⟨0, hN⟩).card := Nat.pos_of_ne_zero hne
  rcases Finset.card_pos.mp hpos with ⟨j, hj⟩
  rw [mem_rankFinset] at hj
  change cutPoint α j.val < cutPoint α 0 at hj
  rw [cutPoint_zero] at hj
  exact not_lt_of_ge (cutPoint_mem_Ico α j.val).1 hj

/-- The `r`-th cut point in increasing order on `[0, 1)`. -/
noncomputable def sortedCut (N : ℕ) (α : ℝ) (hα : Irrational α) (r : Fin N) : ℝ :=
  cutPoint α ((rankEquiv N α hα).symm r).val

theorem sortedCut_rank (N : ℕ) {α : ℝ} (hα : Irrational α) (i : Fin N) :
    sortedCut N α hα (rank N α i) = cutPoint α i.val := by
  unfold sortedCut
  have h : (rankEquiv N α hα).symm (rank N α i) = i :=
    (rankEquiv N α hα).symm_apply_apply i
  rw [h]

theorem sortedCut_zero {N : ℕ} (hN : 0 < N) {α : ℝ} (hα : Irrational α) :
    sortedCut N α hα ⟨0, hN⟩ = cutPoint α 0 := by
  rw [← rank_zero hN α, sortedCut_rank]

theorem sortedCut_zero_eq_zero {N : ℕ} (hN : 0 < N) {α : ℝ} (hα : Irrational α) :
    sortedCut N α hα ⟨0, hN⟩ = 0 := by
  rw [sortedCut_zero hN hα, cutPoint_zero]

theorem sortedCut_strictMono (N : ℕ) {α : ℝ} (hα : Irrational α) :
    StrictMono (sortedCut N α hα) := by
  intro r₁ r₂ hlt
  unfold sortedCut
  rw [← rank_lt_rank_iff N hα]
  change (rankEquiv N α hα) ((rankEquiv N α hα).symm r₁) <
    (rankEquiv N α hα) ((rankEquiv N α hα).symm r₂)
  rw [(rankEquiv N α hα).apply_symm_apply, (rankEquiv N α hα).apply_symm_apply]
  exact hlt

/-- Right endpoint of the `r`-th half-open cell: the next sorted cut point, or `1`
for the last cell `r = N - 1`. -/
noncomputable def sortedCutRight (N : ℕ) (α : ℝ) (hα : Irrational α) (r : Fin N) : ℝ :=
  if h : r.val + 1 < N then sortedCut N α hα ⟨r.val + 1, h⟩ else 1

/-- The `r`-th half-open cell `[c_r, c_{r+1})` on `[0, 1)` (with `c_N = 1`). -/
noncomputable def cell (N : ℕ) (α : ℝ) (hα : Irrational α) (r : Fin N) : Set ℝ :=
  Set.Ico (sortedCut N α hα r) (sortedCutRight N α hα r)

theorem sortedCut_lt_sortedCutRight (N : ℕ) {α : ℝ} (hα : Irrational α) (r : Fin N) :
    sortedCut N α hα r < sortedCutRight N α hα r := by
  unfold sortedCutRight
  split_ifs with h
  · exact sortedCut_strictMono N hα (by rw [Fin.lt_def]; simp)
  · exact (cutPoint_mem_Ico α _).2

theorem sortedCut_mem_cell (N : ℕ) {α : ℝ} (hα : Irrational α) (r : Fin N) :
    sortedCut N α hα r ∈ cell N α hα r :=
  ⟨le_rfl, sortedCut_lt_sortedCutRight N hα r⟩

theorem cutPoint_mem_cell_rank (N : ℕ) {α : ℝ} (hα : Irrational α) (i : Fin N) :
    cutPoint α i.val ∈ cell N α hα (rank N α i) := by
  rw [← sortedCut_rank N hα i]
  exact sortedCut_mem_cell N hα (rank N α i)

theorem cutPoint_zero_mem_cell_zero {N : ℕ} (hN : 0 < N) {α : ℝ} (hα : Irrational α) :
    cutPoint α 0 ∈ cell N α hα ⟨0, hN⟩ := by
  rw [← sortedCut_zero hN hα]
  exact sortedCut_mem_cell N hα ⟨0, hN⟩

theorem cell_nonempty (N : ℕ) {α : ℝ} (hα : Irrational α) (r : Fin N) :
    (cell N α hα r).Nonempty :=
  ⟨sortedCut N α hα r, sortedCut_mem_cell N hα r⟩

theorem cell_subset_Ico (N : ℕ) {α : ℝ} (hα : Irrational α) (r : Fin N) :
    cell N α hα r ⊆ Set.Ico (0 : ℝ) 1 := by
  intro x hx
  refine ⟨le_trans (cutPoint_mem_Ico α _).1 hx.1, lt_of_lt_of_le hx.2 ?_⟩
  unfold sortedCutRight
  split_ifs with h
  · exact le_of_lt (cutPoint_mem_Ico α _).2
  · exact le_rfl

theorem sortedCut_le_iff_le_of_mem_cell (N : ℕ) {α : ℝ} (hα : Irrational α)
    (r k : Fin N) {x : ℝ} (hx : x ∈ cell N α hα r) :
    sortedCut N α hα k ≤ x ↔ k ≤ r := by
  constructor
  · intro hle
    by_contra hnot
    have hrk : r < k := lt_of_not_ge hnot
    have hsucc : r.val + 1 < N := by
      have hklt : k.val < N := k.isLt
      have hrl : r.val < k.val := Fin.lt_def.mp hrk
      omega
    have hright : sortedCutRight N α hα r = sortedCut N α hα ⟨r.val + 1, hsucc⟩ := by
      unfold sortedCutRight
      exact dite_eq_left hsucc
    have hle' : (⟨r.val + 1, hsucc⟩ : Fin N) ≤ k := by
      rw [Fin.le_def]
      change r.val + 1 ≤ k.val
      have hrl : r.val < k.val := Fin.lt_def.mp hrk
      omega
    have hmono : sortedCut N α hα ⟨r.val + 1, hsucc⟩ ≤ sortedCut N α hα k :=
      (sortedCut_strictMono N hα).monotone hle'
    have hlt : x < sortedCut N α hα ⟨r.val + 1, hsucc⟩ := by
      rw [← hright]
      exact hx.2
    linarith
  · intro hkr
    exact le_trans ((sortedCut_strictMono N hα).monotone hkr) hx.1

theorem lt_sortedCut_iff_lt_of_mem_cell (N : ℕ) {α : ℝ} (hα : Irrational α)
    (r k : Fin N) {x : ℝ} (hx : x ∈ cell N α hα r) :
    x < sortedCut N α hα k ↔ r < k := by
  rw [← not_le, sortedCut_le_iff_le_of_mem_cell N hα r k hx, not_le]

theorem cell_pairwise_disjoint (N : ℕ) {α : ℝ} (hα : Irrational α) :
    Pairwise (fun r₁ r₂ : Fin N => Disjoint (cell N α hα r₁) (cell N α hα r₂)) := by
  intro r₁ r₂ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have h12 : r₁ ≤ r₂ := (sortedCut_le_iff_le_of_mem_cell N hα r₂ r₁ hx₂).mp hx₁.1
  have h21 : r₂ ≤ r₁ := (sortedCut_le_iff_le_of_mem_cell N hα r₁ r₂ hx₁).mp hx₂.1
  exact hne (le_antisymm h12 h21)

theorem cell_injective (N : ℕ) {α : ℝ} (hα : Irrational α) :
    Function.Injective (cell N α hα) := by
  intro r₁ r₂ hEq
  by_contra hne
  have hdisj := cell_pairwise_disjoint N hα hne
  have hmem₁ : sortedCut N α hα r₁ ∈ cell N α hα r₁ := sortedCut_mem_cell N hα r₁
  have hmem₂ : sortedCut N α hα r₁ ∈ cell N α hα r₂ := hEq ▸ hmem₁
  exact Set.disjoint_left.mp hdisj hmem₁ hmem₂

theorem card_range_cell (N : ℕ) {α : ℝ} (hα : Irrational α) :
    Nat.card (Set.range (cell N α hα)) = N := by
  rw [← Nat.card_congr (Equiv.ofInjective (cell N α hα) (cell_injective N hα)),
    Nat.card_eq_fintype_card, Fintype.card_fin]

theorem exists_mem_cell_of_mem_Ico {N : ℕ} (hN : 0 < N) {α : ℝ} (hα : Irrational α)
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    ∃ r : Fin N, x ∈ cell N α hα r := by
  classical
  let S : Finset (Fin N) := Finset.univ.filter (fun r : Fin N => sortedCut N α hα r ≤ x)
  have h0S : (⟨0, hN⟩ : Fin N) ∈ S := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [sortedCut_zero_eq_zero hN hα]
    exact hx.1
  have hS : S.Nonempty := ⟨⟨0, hN⟩, h0S⟩
  let r : Fin N := S.max' hS
  have hrS : r ∈ S := Finset.max'_mem S hS
  have hle : sortedCut N α hα r ≤ x := (Finset.mem_filter.mp hrS).2
  refine ⟨r, hle, ?_⟩
  unfold sortedCutRight
  split_ifs with hsucc
  · by_contra hnot
    have hle' : sortedCut N α hα ⟨r.val + 1, hsucc⟩ ≤ x := le_of_not_gt hnot
    have hr'S : (⟨r.val + 1, hsucc⟩ : Fin N) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle'⟩
    have hmax : (⟨r.val + 1, hsucc⟩ : Fin N) ≤ r := Finset.le_max' S ⟨r.val + 1, hsucc⟩ hr'S
    rw [Fin.le_def] at hmax
    change r.val + 1 ≤ r.val at hmax
    omega
  · exact hx.2

theorem iUnion_cell_eq_Ico {N : ℕ} (hN : 0 < N) {α : ℝ} (hα : Irrational α) :
    (⋃ r : Fin N, cell N α hα r) = Set.Ico (0 : ℝ) 1 := by
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset (cell_subset_Ico N hα)
  · intro x hx
    rcases exists_mem_cell_of_mem_Ico hN hα hx with ⟨r, hr⟩
    exact Set.mem_iUnion.mpr ⟨r, hr⟩

theorem existsUnique_cell_of_mem_Ico {N : ℕ} (hN : 0 < N) {α : ℝ} (hα : Irrational α)
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    ∃! r : Fin N, x ∈ cell N α hα r := by
  rcases exists_mem_cell_of_mem_Ico hN hα hx with ⟨r, hr⟩
  refine ⟨r, hr, ?_⟩
  intro r' hr'
  by_contra hne
  exact Set.disjoint_left.mp (cell_pairwise_disjoint N hα hne) hr' hr

/-- The unique cell rank containing `x ∈ [0, 1)`. -/
noncomputable def cellOf {N : ℕ} (hN : 0 < N) {α : ℝ} (hα : Irrational α)
    (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1) : Fin N :=
  Classical.choose (exists_mem_cell_of_mem_Ico hN hα hx)

theorem mem_cellOf {N : ℕ} (hN : 0 < N) {α : ℝ} (hα : Irrational α)
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    x ∈ cell N α hα (cellOf hN hα x hx) :=
  Classical.choose_spec (exists_mem_cell_of_mem_Ico hN hα hx)

theorem cellOf_eq_of_mem_cell {N : ℕ} (hN : 0 < N) {α : ℝ} (hα : Irrational α)
    {r : Fin N} {x : ℝ} (hx : x ∈ cell N α hα r) :
    cellOf hN hα x (cell_subset_Ico N hα r hx) = r := by
  have hmem := mem_cellOf hN hα (cell_subset_Ico N hα r hx)
  by_contra hne
  exact Set.disjoint_left.mp (cell_pairwise_disjoint N hα hne) hmem hx

theorem cellOf_cutPoint_zero {N : ℕ} (hN : 0 < N) {α : ℝ} (hα : Irrational α) :
    cellOf hN hα (cutPoint α 0) (cutPoint_mem_Ico α 0) = ⟨0, hN⟩ :=
  cellOf_eq_of_mem_cell hN hα (cutPoint_zero_mem_cell_zero hN hα)

/-! ## Section 5: Word Constancy on Cells and Word Separation via Prefix Sums -/

theorem floor_add_mul_eq_of_mem_cell (N : ℕ) {α : ℝ} (hα : Irrational α)
    (r : Fin N) (j : Fin N) {x y : ℝ}
    (hx : x ∈ cell N α hα r) (hy : y ∈ cell N α hα r) :
    ⌊x + (j.val : ℝ) * α⌋ = ⌊y + (j.val : ℝ) * α⌋ := by
  have hxI : x ∈ Set.Ico (0 : ℝ) 1 := cell_subset_Ico N hα r hx
  have hyI : y ∈ Set.Ico (0 : ℝ) 1 := cell_subset_Ico N hα r hy
  have hEq : sortedCut N α hα (rank N α j) = cutPoint α j.val := sortedCut_rank N hα j
  rcases lt_or_ge r (rank N α j) with hlt | hle
  · have hxlt : x < cutPoint α j.val := by
      rw [← hEq]
      exact (lt_sortedCut_iff_lt_of_mem_cell N hα r (rank N α j) hx).mpr hlt
    have hylt : y < cutPoint α j.val := by
      rw [← hEq]
      exact (lt_sortedCut_iff_lt_of_mem_cell N hα r (rank N α j) hy).mpr hlt
    rw [floor_add_mul_of_lt α j.val hxI hxlt, floor_add_mul_of_lt α j.val hyI hylt]
  · have hxle : cutPoint α j.val ≤ x := by
      rw [← hEq]
      exact (sortedCut_le_iff_le_of_mem_cell N hα r (rank N α j) hx).mpr hle
    have hyle : cutPoint α j.val ≤ y := by
      rw [← hEq]
      exact (sortedCut_le_iff_le_of_mem_cell N hα r (rank N α j) hy).mpr hle
    rw [floor_add_mul_of_le α j.val hxI hxle, floor_add_mul_of_le α j.val hyI hyle]

theorem rotationWord_eq_of_mem_cell (N : ℕ) {α : ℝ} (hα : Irrational α)
    (r : Fin N) {x y : ℝ} (hx : x ∈ cell N α hα r) (hy : y ∈ cell N α hα r) :
    rotationWord N α x = rotationWord N α y := by
  funext i
  unfold rotationWord wordBit
  have hi := i.isLt
  have hi1 : i.val + 1 < N := by omega
  have hi0 : i.val < N := by omega
  have h1 := floor_add_mul_eq_of_mem_cell N hα r ⟨i.val + 1, hi1⟩ hx hy
  have h0 := floor_add_mul_eq_of_mem_cell N hα r ⟨i.val, hi0⟩ hx hy
  exact congrArg₂ (· - ·) h1 h0

theorem prefixSum_jump_of_lt_cell (N : ℕ) {α : ℝ} (hα : Irrational α)
    {r₁ r₂ : Fin N} (hlt : r₁ < r₂) {x y : ℝ}
    (hx : x ∈ cell N α hα r₁) (hy : y ∈ cell N α hα r₂) :
    let j : Fin N := (rankEquiv N α hα).symm r₂
    0 < j.val ∧
    (∑ i ∈ Finset.range j.val, wordBit α i y) =
      (∑ i ∈ Finset.range j.val, wordBit α i x) + 1 := by
  intro j
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le r₂.val) r₂.isLt
  have hjpos : 0 < j.val := by
    by_contra hnot
    have hj0 : j = ⟨0, hN⟩ := Fin.ext (by change j.val = 0; omega)
    have hr2 : r₂ = ⟨0, hN⟩ := by
      calc
        r₂ = (rankEquiv N α hα) j := ((rankEquiv N α hα).apply_symm_apply r₂).symm
        _ = rank N α ⟨0, hN⟩ := by rw [hj0]; rfl
        _ = ⟨0, hN⟩ := rank_zero hN α
    rw [hr2, Fin.lt_def] at hlt
    change r₁.val < 0 at hlt
    omega
  have hxlt : x < cutPoint α j.val :=
    (lt_sortedCut_iff_lt_of_mem_cell N hα r₁ r₂ hx).mpr hlt
  have hyle : cutPoint α j.val ≤ y := hy.1
  exact ⟨hjpos,
    prefixSum_jump_at_cutPoint α j.val
      (cell_subset_Ico N hα r₁ hx) (cell_subset_Ico N hα r₂ hy) hxlt hyle⟩

theorem rotationWord_ne_of_ne_cell (N : ℕ) {α : ℝ} (hα : Irrational α)
    {r₁ r₂ : Fin N} (hne : r₁ ≠ r₂) {x y : ℝ}
    (hx : x ∈ cell N α hα r₁) (hy : y ∈ cell N α hα r₂) :
    rotationWord N α x ≠ rotationWord N α y := by
  intro hw
  have haux : ∀ {a b : Fin N} {u v : ℝ}, a < b →
      u ∈ cell N α hα a → v ∈ cell N α hα b →
      rotationWord N α u = rotationWord N α v → False := by
    intro a b u v hlt hu hv huv
    let j : Fin N := (rankEquiv N α hα).symm b
    have hjump :
        (∑ i ∈ Finset.range j.val, wordBit α i v) =
          (∑ i ∈ Finset.range j.val, wordBit α i u) + 1 :=
      (prefixSum_jump_of_lt_cell N hα hlt hu hv).2
    have hsumEq :
        (∑ i ∈ Finset.range j.val, wordBit α i u) =
        ∑ i ∈ Finset.range j.val, wordBit α i v := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [Finset.mem_range] at hi
      have hjlt : j.val < N := j.isLt
      have hiN : i < N - 1 := by omega
      exact congrFun huv ⟨i, hiN⟩
    rw [hsumEq] at hjump
    omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact haux hlt hx hy hw
  · exact haux hgt hy hx hw.symm

theorem rotationWord_eq_iff_same_cell (N : ℕ) {α : ℝ} (hα : Irrational α)
    {r₁ r₂ : Fin N} {x y : ℝ}
    (hx : x ∈ cell N α hα r₁) (hy : y ∈ cell N α hα r₂) :
    rotationWord N α x = rotationWord N α y ↔ r₁ = r₂ := by
  constructor
  · intro hw
    by_contra hne
    exact rotationWord_ne_of_ne_cell N hα hne hx hy hw
  · intro heq
    subst heq
    exact rotationWord_eq_of_mem_cell N hα r₁ hx hy

theorem rotationWord_eq_iff_cellOf_eq {N : ℕ} (hN : 0 < N) {α : ℝ} (hα : Irrational α)
    {x y : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    rotationWord N α x = rotationWord N α y ↔ cellOf hN hα x hx = cellOf hN hα y hy :=
  rotationWord_eq_iff_same_cell N hα (mem_cellOf hN hα hx) (mem_cellOf hN hα hy)

/-- The canonical rotation word associated to cell rank `r : Fin N`, evaluated at its
left endpoint `sortedCut N α hα r`. -/
noncomputable def cellWord (N : ℕ) (α : ℝ) (hα : Irrational α) (r : Fin N) :
    Fin (N - 1) → ℤ :=
  rotationWord N α (sortedCut N α hα r)

theorem rotationWord_eq_cellWord_of_mem_cell (N : ℕ) {α : ℝ} (hα : Irrational α)
    (r : Fin N) {x : ℝ} (hx : x ∈ cell N α hα r) :
    rotationWord N α x = cellWord N α hα r :=
  rotationWord_eq_of_mem_cell N hα r hx (sortedCut_mem_cell N hα r)

theorem cellWord_eq_one_iff_forall_mem_cell (N : ℕ) {α : ℝ} (hα : Irrational α)
    (i : Fin (N - 1)) (r : Fin N) :
    cellWord N α hα r i = 1 ↔ ∀ x ∈ cell N α hα r, wordBit α i.val x = 1 := by
  constructor
  · intro h x hx
    have hw : wordBit α i.val x = cellWord N α hα r i :=
      congrFun (rotationWord_eq_cellWord_of_mem_cell N hα r hx) i
    exact hw.trans h
  · intro h
    exact h (sortedCut N α hα r) (sortedCut_mem_cell N hα r)

theorem cellWord_injective (N : ℕ) {α : ℝ} (hα : Irrational α) :
    Function.Injective (cellWord N α hα) := by
  intro r₁ r₂ hEq
  exact (rotationWord_eq_iff_same_cell N hα
    (sortedCut_mem_cell N hα r₁) (sortedCut_mem_cell N hα r₂)).mp hEq

theorem range_rotationWord_eq_range_cellWord {N : ℕ} (hN : 0 < N) {α : ℝ} (hα : Irrational α) :
    Set.range (fun x : Set.Ico (0 : ℝ) 1 => rotationWord N α x.val) =
      Set.range (cellWord N α hα) := by
  ext w
  constructor
  · rintro ⟨⟨x, hx⟩, rfl⟩
    refine ⟨cellOf hN hα x hx, ?_⟩
    exact (rotationWord_eq_cellWord_of_mem_cell N hα _ (mem_cellOf hN hα hx)).symm
  · rintro ⟨r, rfl⟩
    exact ⟨⟨sortedCut N α hα r, cell_subset_Ico N hα r (sortedCut_mem_cell N hα r)⟩, rfl⟩

theorem card_range_cellWord (N : ℕ) {α : ℝ} (hα : Irrational α) :
    Nat.card (Set.range (cellWord N α hα)) = N := by
  rw [← Nat.card_congr (Equiv.ofInjective (cellWord N α hα) (cellWord_injective N hα)),
    Nat.card_eq_fintype_card, Fintype.card_fin]

theorem card_image_cellWord (N : ℕ) {α : ℝ} (hα : Irrational α)
    [DecidableEq (Fin (N - 1) → ℤ)] :
    (Finset.univ.image (cellWord N α hα)).card = N := by
  rw [Finset.card_image_of_injective _ (cellWord_injective N hα),
    Finset.card_univ, Fintype.card_fin]

end RotationRanks

end

end Papers.circle_search
