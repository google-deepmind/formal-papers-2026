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
public import Papers.circle_search.PairedCover
public import Papers.circle_search.CircleSearch
public import Papers.circle_search.CircleMultiRound

/-!
# RotationSearch1

Part of the Lean 4 formalization of `other/circle-search` (Hexagon `2612.05288v1`).
-/

namespace Papers.circle_search

@[expose] public section

open Finset
open CircleSearch
open CircleMultiRound

namespace RotationSearch

/-! ## Private Modular Helpers (copied from `CircleSearch.lean`) -/

lemma mod_add_left_eq (a b n : ℕ) : (a % n + b) % n = (a + b) % n := by
  rw [Nat.add_mod (a % n) b n, Nat.mod_mod, ← Nat.add_mod]

lemma add_mod_right_eq (a b n : ℕ) : (a + b % n) % n = (a + b) % n := by
  rw [Nat.add_mod a (b % n) n, Nat.mod_mod, ← Nat.add_mod]

lemma mod_add_cancel {N u a b : ℕ} (ha : a < N) (hb : b < N)
    (h : (u + a) % N = (u + b) % N) : a = b := by
  have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le a) ha
  have step : ∀ {x y : ℕ}, x ≤ y → y < N → (u + x) % N = (u + y) % N → x = y := by
    intro x y hxy hy hmod
    set r := (u + x) % N
    have hr : r < N := Nat.mod_lt _ hN
    have h1 : (r + (y - x)) % N = r := by
      calc
        (r + (y - x)) % N
            = (u + x + (y - x)) % N := mod_add_left_eq (u + x) (y - x) N
        _ = (u + y) % N := by congr 1; omega
        _ = r := hmod.symm
    by_cases hlt : r + (y - x) < N
    · rw [Nat.mod_eq_of_lt hlt] at h1
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1
      omega
  rcases le_total a b with hab | hba
  · exact step hab hb h
  · exact (step hba ha h.symm).symm

/-! ## Elementary Floor & Fractional Part Helpers -/

lemma floor_add_int (a : ℝ) (z : ℤ) : ⌊a + (z : ℝ)⌋ = ⌊a⌋ + z := by
  rw [Int.floor_eq_iff]
  have h1 := Int.floor_le a
  have h2 := Int.lt_floor_add_one a
  push_cast
  constructor <;> linarith

lemma floor_sub_int (a : ℝ) (z : ℤ) : ⌊a - (z : ℝ)⌋ = ⌊a⌋ - z := by
  have h := floor_add_int a (-z)
  simpa [sub_eq_add_neg] using h

lemma fract_add_int (a : ℝ) (z : ℤ) : Int.fract (a + (z : ℝ)) = Int.fract a := by
  unfold Int.fract
  rw [floor_add_int]
  push_cast
  ring

lemma fract_sub_int (a : ℝ) (z : ℤ) : Int.fract (a - (z : ℝ)) = Int.fract a := by
  have h := fract_add_int a (-z)
  simpa [sub_eq_add_neg] using h

lemma fract_eq_self_of_mem {a : ℝ} (h0 : 0 ≤ a) (h1 : a < 1) : Int.fract a = a := by
  have hf : ⌊a⌋ = 0 := by
    rw [Int.floor_eq_iff]
    norm_num
    exact ⟨h0, h1⟩
  unfold Int.fract
  rw [hf]
  simp

lemma floor_diff_bounds (A B : ℝ) :
    ⌊A - B⌋ ≤ ⌊A⌋ - ⌊B⌋ ∧ ⌊A⌋ - ⌊B⌋ ≤ ⌊A - B⌋ + 1 := by
  have hA1 := Int.floor_le A
  have hA2 := Int.lt_floor_add_one A
  have hB1 := Int.floor_le B
  have hB2 := Int.lt_floor_add_one B
  have hD1 := Int.floor_le (A - B)
  have hD2 := Int.lt_floor_add_one (A - B)
  constructor
  · have hlt : ((⌊A - B⌋ - 1 : ℤ) : ℝ) < ((⌊A⌋ - ⌊B⌋ : ℤ) : ℝ) := by
      push_cast; linarith
    have hltZ : ⌊A - B⌋ - 1 < ⌊A⌋ - ⌊B⌋ := by exact_mod_cast hlt
    omega
  · have hlt : ((⌊A⌋ - ⌊B⌋ : ℤ) : ℝ) < ((⌊A - B⌋ + 2 : ℤ) : ℝ) := by
      push_cast; linarith
    have hltZ : ⌊A⌋ - ⌊B⌋ < ⌊A - B⌋ + 2 := by exact_mod_cast hlt
    omega

lemma irrational_mul_nat_ne_int {α : ℝ} (hirr : Irrational α) {k : ℕ} (hk : 0 < k) (z : ℤ) :
    (k : ℝ) * α ≠ (z : ℝ) := by
  intro heq
  apply hirr
  refine ⟨(z : ℚ) / (k : ℚ), ?_⟩
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  push_cast
  field_simp [hk0]
  linarith

lemma irrational_fract_pos {α : ℝ} (hirr : Irrational α) {k : ℕ} (hk : 0 < k) :
    0 < Int.fract ((k : ℝ) * α) := by
  have hnn := Int.fract_nonneg ((k : ℝ) * α)
  by_contra hle
  have h0 : Int.fract ((k : ℝ) * α) = 0 := le_antisymm (not_lt.mp hle) hnn
  unfold Int.fract at h0
  exact irrational_mul_nat_ne_int hirr hk ⌊(k : ℝ) * α⌋ (by linarith)

/-! ## Rotation Word Model & Adaptive Search Strategies -/

/-- Integer height change `w_i(x) = ⌊x + (i + 1) * α⌋ - ⌊x + i * α⌋` (Equation `(def)`). -/
noncomputable def rotHeightDiff (α x : ℝ) (i : ℕ) : ℤ :=
  ⌊x + ((i + 1 : ℕ) : ℝ) * α⌋ - ⌊x + (i : ℝ) * α⌋

/-- Boolean bit `w_i(x) = 1` for the rotation word at site `i`. -/
noncomputable def rotBit (α x : ℝ) (i : ℕ) : Bool :=
  decide (rotHeightDiff α x i = 1)

/-- Full length-`(N - 1)` rotation word determined by intercept `x ∈ [0, 1)`. -/
noncomputable def rotWord (N : ℕ) (α x : ℝ) : Fin (N - 1) → Bool :=
  fun i => rotBit α x i.val

lemma rotHeightDiff_zero_or_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) (x : ℝ) (i : ℕ) :
    rotHeightDiff α x i = 0 ∨ rotHeightDiff α x i = 1 := by
  unfold rotHeightDiff
  have h1 : x + (i : ℝ) * α ≤ x + ((i + 1 : ℕ) : ℝ) * α := by
    push_cast; nlinarith
  have hle : ⌊x + (i : ℝ) * α⌋ ≤ ⌊x + ((i + 1 : ℕ) : ℝ) * α⌋ := Int.floor_mono h1
  have h2 : x + ((i + 1 : ℕ) : ℝ) * α < ((⌊x + (i : ℝ) * α⌋ + 2 : ℤ) : ℝ) := by
    have := Int.lt_floor_add_one (x + (i : ℝ) * α)
    push_cast; linarith
  have hlt : ⌊x + ((i + 1 : ℕ) : ℝ) * α⌋ < ⌊x + (i : ℝ) * α⌋ + 2 := by
    have hfl := Int.floor_le (x + ((i + 1 : ℕ) : ℝ) * α)
    have : ((⌊x + ((i + 1 : ℕ) : ℝ) * α⌋ : ℤ) : ℝ) < ((⌊x + (i : ℝ) * α⌋ + 2 : ℤ) : ℝ) :=
      lt_of_le_of_lt hfl h2
    exact_mod_cast this
  omega

lemma rotHeightDiff_eq_if_rotBit {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) (x : ℝ) (i : ℕ) :
    rotHeightDiff α x i = if rotBit α x i = true then 1 else 0 := by
  rcases rotHeightDiff_zero_or_one hα0 hα1 x i with h0 | h1
  · simp [rotBit, h0]
  · simp [rotBit, h1]

/-- Adaptive `r`-round strategy revealing bits `w_i(x)` (`i : Fin (N - 1)`) of a rotation word. -/
inductive RotStrategy (N : ℕ) : ℕ → ℕ → Type
  | done (r s : ℕ) : RotStrategy N r s
  | ask {r s : ℕ} (k : ℕ) (hk : k ≤ s)
      (sites : Fin k → Fin (N - 1))
      (next : (Fin k → Bool) → RotStrategy N r (s - k)) :
      RotStrategy N (r + 1) s

/-- Transcript-separation predicate for `RotStrategy` on two intercepts `x, y ∈ [0, 1)`. -/
def rotDistinguishes (α : ℝ) : ∀ {N r s : ℕ}, RotStrategy N r s → ℝ → ℝ → Prop
  | _, _, _, .done _ _, _, _ => False
  | _, _, _, .ask _ _ sites next, x, y =>
      (∃ j, rotBit α x (sites j).val ≠ rotBit α y (sites j).val) ∨
      ((∀ j, rotBit α x (sites j).val = rotBit α y (sites j).val) ∧
       rotDistinguishes α (next (fun j => rotBit α x (sites j).val)) x y)

/-- A `RotStrategy` solves the rotation-word search problem iff it distinguishes any two
    intercepts `x, y ∈ [0, 1)` producing different length-`(N - 1)` rotation words. -/
def RotSeparates (N : ℕ) (α : ℝ) {r s : ℕ} (S : RotStrategy N r s) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → x < 1 → 0 ≤ y → y < 1 →
    rotWord N α x ≠ rotWord N α y → rotDistinguishes α S x y

lemma exists_trivial_rotStrategy {N r : ℕ} (hr : 1 ≤ r) (α : ℝ) :
    ∃ S : RotStrategy N r (N - 1), RotSeparates N α S := by
  cases r with
  | zero => omega
  | succ u =>
    refine ⟨RotStrategy.ask (N - 1) (le_refl _) (fun i => i)
      (fun _ => RotStrategy.done u (N - 1 - (N - 1))), ?_⟩
    intro x y _ _ _ _ hne
    left
    by_contra hall
    apply hne
    funext i
    by_contra hi
    exact hall ⟨i, hi⟩

/-- Optimal worst-case `r`-round cost `D_r(N, α)` for determining a length-`(N - 1)`
rotation word. -/
noncomputable def rotCost (r N : ℕ) (α : ℝ) : ℕ :=
  open Classical in
  if h : ∃ C : ℕ, ∃ S : RotStrategy N r C, RotSeparates N α S then
    Nat.find h
  else
    0

lemma rotCost_spec {r N : ℕ} (hr : 1 ≤ r) (α : ℝ) :
    ∃ S : RotStrategy N r (rotCost r N α), RotSeparates N α S := by
  classical
  have hex : ∃ C : ℕ, ∃ S : RotStrategy N r C, RotSeparates N α S :=
    ⟨N - 1, exists_trivial_rotStrategy hr α⟩
  unfold rotCost
  rw [dite_eq_left hex]
  exact Nat.find_spec hex

lemma rotCost_le {r N C : ℕ} {α : ℝ} (S : RotStrategy N r C) (hS : RotSeparates N α S) :
    rotCost r N α ≤ C := by
  classical
  have hex : ∃ C' : ℕ, ∃ S' : RotStrategy N r C', RotSeparates N α S' := ⟨C, S, hS⟩
  unfold rotCost
  rw [dite_eq_left hex]
  exact Nat.find_min' hex ⟨S, hS⟩

/-! ## Exact Reduction to Ranks & Equation `(tel)` -/

/-- Phase circle cut points `t_j = {-j * α}` (`0 ≤ j < N`). -/
noncomputable def phasePt (α : ℝ) (j : ℕ) : ℝ :=
  Int.fract (-(j : ℝ) * α)

lemma phasePt_zero (α : ℝ) : phasePt α 0 = 0 := by
  simp [phasePt]

lemma phasePt_nonneg (α : ℝ) (j : ℕ) : 0 ≤ phasePt α j :=
  Int.fract_nonneg _

lemma phasePt_lt_one (α : ℝ) (j : ℕ) : phasePt α j < 1 :=
  Int.fract_lt_one _

lemma phasePt_injective {α : ℝ} (hirr : Irrational α) {j₁ j₂ : ℕ}
    (heq : phasePt α j₁ = phasePt α j₂) : j₁ = j₂ := by
  unfold phasePt Int.fract at heq
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · exfalso
    have hmul : ((j₂ - j₁ : ℕ) : ℝ) * α =
        ((⌊-(j₁ : ℝ) * α⌋ - ⌊-(j₂ : ℝ) * α⌋ : ℤ) : ℝ) := by
      have hcast : ((j₂ - j₁ : ℕ) : ℝ) = (j₂ : ℝ) - (j₁ : ℝ) := Nat.cast_sub (le_of_lt hlt)
      rw [hcast]; push_cast; linarith
    exact irrational_mul_nat_ne_int hirr (by omega) _ hmul
  · rfl
  · exfalso
    have hmul : ((j₁ - j₂ : ℕ) : ℝ) * α =
        ((⌊-(j₂ : ℝ) * α⌋ - ⌊-(j₁ : ℝ) * α⌋ : ℤ) : ℝ) := by
      have hcast : ((j₁ - j₂ : ℕ) : ℝ) = (j₁ : ℝ) - (j₂ : ℝ) := Nat.cast_sub (le_of_lt hgt)
      rw [hcast]; push_cast; linarith
    exact irrational_mul_nat_ne_int hirr (by omega) _ hmul

/-- Exact characterization: `w_i(z) = 1` iff `z ∈ [t_{i+1}, t_i)` in cyclic order on `[0, 1)`. -/
theorem rotBit_iff_cyclic {α : ℝ} (hirr : Irrational α) (hα0 : 0 < α) (hα1 : α < 1 / 2)
    {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (i : ℕ) :
    rotBit α z i = true ↔
      (if phasePt α (i + 1) < phasePt α i then
        phasePt α (i + 1) ≤ z ∧ z < phasePt α i
      else
        phasePt α (i + 1) ≤ z ∨ z < phasePt α i) := by
  rw [rotBit, decide_eq_true_eq]
  set n : ℤ := ⌊(i : ℝ) * α⌋
  set f : ℝ := Int.fract ((i : ℝ) * α)
  have hf_eq : (i : ℝ) * α = (n : ℝ) + f := by
    dsimp only [n, f]; unfold Int.fract; ring
  have hdiff : rotHeightDiff α z i = ⌊z + f + α⌋ - ⌊z + f⌋ := by
    unfold rotHeightDiff
    have h1 : z + ((i + 1 : ℕ) : ℝ) * α = (z + f + α) + (n : ℝ) := by
      push_cast; linarith
    have h2 : z + (i : ℝ) * α = (z + f) + (n : ℝ) := by linarith
    rw [h1, h2, floor_add_int, floor_add_int]
    omega
  rw [hdiff]
  by_cases hi0 : i = 0
  · subst hi0
    have hf0 : f = 0 := by simp [f]
    have hb0 : phasePt α 0 = 0 := phasePt_zero α
    have ha_eq : phasePt α 1 = 1 - α := by
      unfold phasePt
      have h1 : -((1 : ℕ) : ℝ) * α = (1 - α) + ((-1 : ℤ) : ℝ) := by push_cast; ring
      rw [h1, fract_add_int, fract_eq_self_of_mem (by linarith) (by linarith)]
    rw [hf0, hb0, ha_eq, ite_eq_right (by linarith)]
    have hfz : ⌊z + 0⌋ = 0 := by
      rw [add_zero, Int.floor_eq_iff]; norm_num; exact ⟨hz0, hz1⟩
    rw [hfz, sub_zero, add_zero]
    have h1 : ⌊z + α⌋ = 1 ↔ 1 ≤ z + α ∧ z + α < 2 := by
      rw [Int.floor_eq_iff]; norm_num
    rw [h1]
    constructor
    · intro h; left; linarith
    · intro h
      rcases h with hle | hlt
      · exact ⟨by linarith, by linarith⟩
      · linarith
  · have hi_pos : 0 < i := by omega
    have hf_pos : 0 < f := irrational_fract_pos hirr hi_pos
    have hf_lt1 : f < 1 := Int.fract_lt_one _
    have hb_eq : phasePt α i = 1 - f := by
      unfold phasePt
      have h1 : -(i : ℝ) * α = (1 - f) + ((-(n + 1) : ℤ) : ℝ) := by push_cast; linarith
      rw [h1, fract_add_int, fract_eq_self_of_mem (by linarith) (by linarith)]
    have hfa_ne1 : f + α ≠ 1 := by
      intro h1
      have hmul : ((i + 1 : ℕ) : ℝ) * α = ((n + 1 : ℤ) : ℝ) := by push_cast; linarith
      exact irrational_mul_nat_ne_int hirr (by omega) (n + 1) hmul
    rcases lt_or_gt_of_ne hfa_ne1 with hlt1 | hgt1
    · have ha_eq : phasePt α (i + 1) = 1 - f - α := by
        unfold phasePt
        have h1 : -((i + 1 : ℕ) : ℝ) * α = (1 - f - α) + ((-(n + 1) : ℤ) : ℝ) := by
          push_cast; linarith
        rw [h1, fract_add_int, fract_eq_self_of_mem (by linarith) (by linarith)]
      rw [ha_eq, hb_eq, ite_eq_left (by linarith)]
      by_cases h1 : z < 1 - f - α
      · have hf1 : ⌊z + f⌋ = 0 := by rw [Int.floor_eq_iff]; norm_num; constructor <;> linarith
        have hf2 : ⌊z + f + α⌋ = 0 := by rw [Int.floor_eq_iff]; norm_num; constructor <;> linarith
        rw [hf1, hf2]; constructor <;> intro h <;> linarith
      · by_cases h2 : z < 1 - f
        · have hf1 : ⌊z + f⌋ = 0 := by rw [Int.floor_eq_iff]; norm_num; constructor <;> linarith
          have hf2 : ⌊z + f + α⌋ = 1 := by rw [Int.floor_eq_iff]; norm_num; constructor <;> linarith
          rw [hf1, hf2]; simp only [sub_zero, true_iff]; exact ⟨by linarith, h2⟩
        · have hf1 : ⌊z + f⌋ = 1 := by rw [Int.floor_eq_iff]; norm_num; constructor <;> linarith
          have hf2 : ⌊z + f + α⌋ = 1 := by rw [Int.floor_eq_iff]; norm_num; constructor <;> linarith
          rw [hf1, hf2]; constructor <;> intro h <;> linarith
    · have ha_eq : phasePt α (i + 1) = 2 - f - α := by
        unfold phasePt
        have h1 : -((i + 1 : ℕ) : ℝ) * α = (2 - f - α) + ((-(n + 2) : ℤ) : ℝ) := by
          push_cast; linarith
        rw [h1, fract_add_int, fract_eq_self_of_mem (by linarith) (by linarith)]
      rw [ha_eq, hb_eq, ite_eq_right (by linarith)]
      by_cases h1 : z < 1 - f
      · have hf1 : ⌊z + f⌋ = 0 := by rw [Int.floor_eq_iff]; norm_num; constructor <;> linarith
        have hf2 : ⌊z + f + α⌋ = 1 := by rw [Int.floor_eq_iff]; norm_num; constructor <;> linarith
        rw [hf1, hf2]; simp only [sub_zero, true_iff]; exact Or.inr h1
      · by_cases h2 : z < 2 - f - α
        · have hf1 : ⌊z + f⌋ = 1 := by rw [Int.floor_eq_iff]; norm_num; constructor <;> linarith
          have hf2 : ⌊z + f + α⌋ = 1 := by rw [Int.floor_eq_iff]; norm_num; constructor <;> linarith
          rw [hf1, hf2]; constructor <;> intro h
          · omega
          · rcases h with h' | h' <;> linarith
        · have hf1 : ⌊z + f⌋ = 1 := by rw [Int.floor_eq_iff]; norm_num; constructor <;> linarith
          have hf2 : ⌊z + f + α⌋ = 2 := by rw [Int.floor_eq_iff]; norm_num; constructor <;> linarith
          rw [hf1, hf2]; constructor
          · intro _; exact Or.inl (by linarith)
          · intro _; norm_num

/-- Rank of `t_j` among `{t_0, ..., t_{N - 1}}` in increasing order on `[0, 1)`. -/
noncomputable def phaseRank (N : ℕ) (α : ℝ) (j : Fin N) : ℕ :=
  ((Finset.univ : Finset (Fin N)).filter (fun m => phasePt α m.val < phasePt α j.val)).card

lemma phaseRank_lt (N : ℕ) (α : ℝ) (j : Fin N) : phaseRank N α j < N := by
  unfold phaseRank
  have hsub : (Finset.univ.filter (fun m : Fin N => phasePt α m.val < phasePt α j.val)) ⊂
      Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ _, ?_⟩
    intro heq
    have hmem : j ∈ Finset.univ.filter (fun m : Fin N => phasePt α m.val < phasePt α j.val) := by
      rw [heq]; exact Finset.mem_univ j
    rw [Finset.mem_filter] at hmem
    exact lt_irrefl _ hmem.2
  have hlt := Finset.card_lt_card hsub
  simpa using hlt

lemma phaseRank_strictMono {N : ℕ} {α : ℝ} (hirr : Irrational α) (j₁ j₂ : Fin N) :
    phasePt α j₁.val < phasePt α j₂.val ↔ phaseRank N α j₁ < phaseRank N α j₂ := by
  have hfwd : ∀ a b : Fin N, phasePt α a.val < phasePt α b.val →
      phaseRank N α a < phaseRank N α b := by
    intro a b hab
    unfold phaseRank
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro m hm
      rw [Finset.mem_filter] at hm ⊢
      exact ⟨Finset.mem_univ m, lt_trans hm.2 hab⟩
    · intro heq
      have hmem : a ∈ Finset.univ.filter (fun m : Fin N => phasePt α m.val < phasePt α b.val) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩
      rw [← heq, Finset.mem_filter] at hmem
      exact lt_irrefl _ hmem.2
  constructor
  · exact hfwd j₁ j₂
  · intro hr
    rcases lt_trichotomy (phasePt α j₁.val) (phasePt α j₂.val) with hlt | heq | hgt
    · exact hlt
    · exfalso
      have : j₁ = j₂ := Fin.ext (phasePt_injective hirr heq)
      subst this
      exact lt_irrefl _ hr
    · exfalso
      have := hfwd j₂ j₁ hgt
      omega

lemma phaseRank_zero {N : ℕ} (hN : 0 < N) (α : ℝ) : phaseRank N α ⟨0, hN⟩ = 0 := by
  unfold phaseRank
  have hemp : Finset.univ.filter (fun m : Fin N => phasePt α m.val < phasePt α 0) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro m hm
    rw [Finset.mem_filter, phasePt_zero] at hm
    exact not_lt.mpr (phasePt_nonneg α m.val) hm.2
  rw [hemp]
  rfl

lemma phaseRank_pos_of_ne_zero {N : ℕ} {α : ℝ} (hirr : Irrational α) (j : Fin N) (hj : j.val ≠ 0) :
    0 < phaseRank N α j := by
  have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hpt : phasePt α 0 < phasePt α j.val := by
    have hnn := phasePt_nonneg α j.val
    rw [phasePt_zero]
    by_contra hle
    have h0 : phasePt α j.val = phasePt α 0 := by rw [phasePt_zero]; linarith
    exact hj (phasePt_injective hirr h0)
  have hlt := (phaseRank_strictMono hirr ⟨0, hN⟩ j).mp hpt
  rw [phaseRank_zero hN α] at hlt
  exact hlt

/-- Rank function `Fin N → Fin N` sending cell index `j` to its rank in `[0, 1)`. -/
noncomputable def phaseRankFin (N : ℕ) (α : ℝ) (j : Fin N) : Fin N :=
  ⟨phaseRank N α j, phaseRank_lt N α j⟩

lemma phaseRankFin_bijective {N : ℕ} {α : ℝ} (hirr : Irrational α) :
    Function.Bijective (phaseRankFin N α) := by
  have hinj : Function.Injective (phaseRankFin N α) := by
    intro a b hab
    have hv : phaseRank N α a = phaseRank N α b := congrArg Fin.val hab
    rcases lt_trichotomy (phasePt α a.val) (phasePt α b.val) with hlt | heq | hgt
    · have := (phaseRank_strictMono hirr a b).mp hlt; omega
    · exact Fin.ext (phasePt_injective hirr heq)
    · have := (phaseRank_strictMono hirr b a).mp hgt; omega
  refine ⟨hinj, ?_⟩
  have himg : Finset.univ.image (phaseRankFin N α) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injective Finset.univ hinj]
  intro r
  have hmem : r ∈ Finset.univ.image (phaseRankFin N α) := by
    rw [himg]; exact Finset.mem_univ r
  rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
  exact ⟨j, hj⟩

/-- Inverse of `phaseRankFin`: maps rank `r : Fin N` to the unique cell index `j : Fin N`
    having `phaseRankFin N α j = r`. -/
noncomputable def rankToIdx (N : ℕ) (α : ℝ) (hirr : Irrational α) (r : Fin N) : Fin N :=
  Classical.choose ((phaseRankFin_bijective (N := N) hirr).2 r)

lemma phaseRankFin_rankToIdx {N : ℕ} {α : ℝ} (hirr : Irrational α) (r : Fin N) :
    phaseRankFin N α (rankToIdx N α hirr r) = r :=
  Classical.choose_spec ((phaseRankFin_bijective (N := N) hirr).2 r)

lemma rankToIdx_phaseRankFin {N : ℕ} {α : ℝ} (hirr : Irrational α) (j : Fin N) :
    rankToIdx N α hirr (phaseRankFin N α j) = j :=
  (phaseRankFin_bijective (N := N) hirr).1 (phaseRankFin_rankToIdx hirr _)

/-- Width (number of covered cells) of test `i` in rank order:
`(rank(t_i) - rank(t_{i+1})) mod N`. -/
noncomputable def rotTestWidth (N : ℕ) (α : ℝ) (i : Fin (N - 1)) : ℕ :=
  let u := phaseRank N α ⟨i.val + 1, by omega⟩
  let v := phaseRank N α ⟨i.val, by omega⟩
  (v + N - u) % N

/-- Test `i` expressed directly on rank `r : Fin N` is literally a cyclic arc
`inArc N (d_i) u_i`! -/
theorem rotBit_eq_inArc_rank {N : ℕ} {α : ℝ} (hirr : Irrational α)
    (hα0 : 0 < α) (hα1 : α < 1 / 2) (i : Fin (N - 1)) (r : Fin N) :
    rotBit α (phasePt α (rankToIdx N α hirr r).val) i.val =
      inArc N (rotTestWidth N α i) (phaseRankFin N α ⟨i.val + 1, by omega⟩) r := by
  have hN : 0 < N := by have := i.isLt; omega
  set j := rankToIdx N α hirr r
  have hrj : phaseRank N α j = r.val := congrArg Fin.val (phaseRankFin_rankToIdx hirr r)
  set j1 : Fin N := ⟨i.val + 1, by omega⟩
  set j0 : Fin N := ⟨i.val, by omega⟩
  set u := phaseRank N α j1
  set v := phaseRank N α j0
  have huN : u < N := phaseRank_lt N α j1
  have hvN : v < N := phaseRank_lt N α j0
  have hrN : r.val < N := r.isLt
  have hiff :=
    rotBit_iff_cyclic hirr hα0 hα1 (phasePt_nonneg α j.val) (phasePt_lt_one α j.val) i.val
  have hord : ∀ a b : Fin N, phasePt α a.val ≤ phasePt α b.val ↔
    phaseRank N α a ≤ phaseRank N α b := by
    intro a b
    rw [← not_lt, ← not_lt]
    exact not_congr (phaseRank_strictMono hirr b a)
  apply Bool.eq_iff_iff.mpr
  rw [hiff]
  unfold inArc rotTestWidth
  change (if phasePt α j1.val < phasePt α j0.val then
      phasePt α j1.val ≤ phasePt α j.val ∧ phasePt α j.val < phasePt α j0.val
    else
      phasePt α j1.val ≤ phasePt α j.val ∨ phasePt α j.val < phasePt α j0.val) ↔
    decide ((r.val + N - u) % N < (v + N - u) % N) = true
  rw [decide_eq_true_eq]
  have hunev : u ≠ v := by
    intro huv
    have : j1 = j0 := (phaseRankFin_bijective hirr).1 (Fin.ext huv)
    have := congrArg Fin.val this
    dsimp only [j1, j0] at this
    omega
  by_cases huv : u < v
  · have hpt : phasePt α j1.val < phasePt α j0.val := (phaseRank_strictMono hirr j1 j0).mpr huv
    rw [ite_eq_left hpt, hord j1 j, phaseRank_strictMono hirr j j0, hrj]
    have hvu : (v + N - u) % N = v - u := by
      have heq : v + N - u = (v - u) + N := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hvu]
    change (u ≤ r.val ∧ r.val < v) ↔ (r.val + N - u) % N < v - u
    by_cases hru : u ≤ r.val
    · have hrdist : (r.val + N - u) % N = r.val - u := by
        have heq : r.val + N - u = (r.val - u) + N := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hrdist]
      constructor
      · intro ⟨_, hrv⟩; omega
      · intro h; exact ⟨hru, by omega⟩
    · have hrdist : (r.val + N - u) % N = r.val + N - u := Nat.mod_eq_of_lt (by omega)
      rw [hrdist]
      constructor
      · intro ⟨h, _⟩; exact False.elim (hru h)
      · intro h; omega
  · have hpt : ¬ phasePt α j1.val < phasePt α j0.val := by
      rw [phaseRank_strictMono hirr j1 j0]
      exact huv
    rw [ite_eq_right hpt, hord j1 j, phaseRank_strictMono hirr j j0, hrj]
    have hvu : (v + N - u) % N = v + N - u := Nat.mod_eq_of_lt (by omega)
    rw [hvu]
    change (u ≤ r.val ∨ r.val < v) ↔ (r.val + N - u) % N < v + N - u
    by_cases hru : u ≤ r.val
    · have hrdist : (r.val + N - u) % N = r.val - u := by
        have heq : r.val + N - u = (r.val - u) + N := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hrdist]
      constructor
      · intro _; omega
      · intro _; exact Or.inl hru
    · have hrdist : (r.val + N - u) % N = r.val + N - u := Nat.mod_eq_of_lt (by omega)
      rw [hrdist]
      constructor
      · intro h; rcases h with h | h <;> omega
      · intro h; exact Or.inr (by omega)

/-- **Equation `(tel)`**: Exact telescoping formula for the width `d_i` of test `i` in rank order:
    `(rotTestWidth N α i : ℤ) = ⌊(i + 1) * α⌋ - ⌊(i + 1 - N) * α⌋`. -/
theorem rotTestWidth_telescoping {N : ℕ} {α : ℝ} (hirr : Irrational α)
    (hα0 : 0 < α) (hα1 : α < 1 / 2) (i : Fin (N - 1)) :
    (rotTestWidth N α i : ℤ) =
      ⌊((i.val + 1 : ℤ) : ℝ) * α⌋ - ⌊(((i.val + 1 : ℤ) - (N : ℤ)) : ℝ) * α⌋ := by
  have hN : 0 < N := by have := i.isLt; omega
  set d := rotTestWidth N α i
  set u := phaseRankFin N α ⟨i.val + 1, by omega⟩
  have hd_lt : d < N := Nat.mod_lt _ hN
  -- Step 1: `d` equals the number of ranks `r : Fin N` where `inArc N d u r = true`.
  have hcard_arc : ((Finset.univ : Finset (Fin N)).filter (fun r => inArc N d u r = true)).card =
    d := by
    let f : Fin d → Fin N := fun t => shiftV N hN u t.val
    have hf_inj : Function.Injective f := by
      intro t₁ t₂ heq
      have hv : (u.val + t₁.val) % N = (u.val + t₂.val) % N := congrArg Fin.val heq
      exact Fin.ext (mod_add_cancel (Nat.lt_trans t₁.isLt hd_lt) (Nat.lt_trans t₂.isLt hd_lt) hv)
    have hset_eq : (Finset.univ : Finset (Fin N)).filter (fun r => inArc N d u r = true) =
        Finset.univ.image f := by
      ext r
      rw [Finset.mem_filter, Finset.mem_image]
      constructor
      · intro ⟨_, hr⟩
        have hlt : (r.val + N - u.val) % N < d := by simpa [inArc] using hr
        refine ⟨⟨(r.val + N - u.val) % N, hlt⟩, Finset.mem_univ _, ?_⟩
        exact shiftV_distMod hN u r
      · intro ⟨t, _, ht⟩
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← ht]
        change inArc N d u (shiftV N hN u t.val) = true
        unfold inArc
        have hrec : (u.val + ((shiftV N hN u t.val).val + N - u.val) % N) % N =
            (u.val + t.val) % N := by
          rw [add_mod_right_eq]
          have : u.val + ((shiftV N hN u t.val).val + N - u.val) =
              (shiftV N hN u t.val).val + N := by have := u.isLt; omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (shiftV N hN u t.val).isLt]
          rfl
        have hdist : ((shiftV N hN u t.val).val + N - u.val) % N = t.val :=
          mod_add_cancel (Nat.mod_lt _ hN) (Nat.lt_trans t.isLt hd_lt) hrec
        rw [hdist]
        simp [t.isLt]
    rw [hset_eq, Finset.card_image_of_injective Finset.univ hf_inj]
    simp
  -- Step 2: Reindex via `phaseRankFin` to sum `rotHeightDiff α (phasePt α j) i` over `j ∈ range N`.
  have hsum_eq : (d : ℤ) = ∑ j ∈ Finset.range N, rotHeightDiff α (phasePt α j) i.val := by
    have h1 : (d : ℤ) = ∑ r : Fin N, (if inArc N d u r = true then (1 : ℤ) else 0) := by
      rw [← Finset.sum_filter]
      simp [hcard_arc]
    have h2 : ∑ r : Fin N, (if inArc N d u r = true then (1 : ℤ) else 0) =
        ∑ r : Fin N, rotHeightDiff α (phasePt α (rankToIdx N α hirr r).val) i.val := by
      apply Finset.sum_congr rfl
      intro r _
      rw [rotHeightDiff_eq_if_rotBit hα0 hα1, rotBit_eq_inArc_rank hirr hα0 hα1 i r]
    have h3 : ∑ r : Fin N, rotHeightDiff α (phasePt α (rankToIdx N α hirr r).val) i.val =
        ∑ j : Fin N, rotHeightDiff α (phasePt α j.val) i.val := by
      refine Finset.sum_bij (fun r _ => rankToIdx N α hirr r) (fun _ _ => Finset.mem_univ _) ?_ ?_
        (fun _ _ => rfl)
      · intro r₁ _ r₂ _ heq
        have := congrArg (phaseRankFin N α) heq
        rwa [phaseRankFin_rankToIdx, phaseRankFin_rankToIdx] at this
      · intro j _
        exact ⟨phaseRankFin N α j, Finset.mem_univ _, rankToIdx_phaseRankFin hirr j⟩
    have h4 : ∑ j : Fin N, rotHeightDiff α (phasePt α j.val) i.val =
        ∑ j ∈ Finset.range N, rotHeightDiff α (phasePt α j) i.val := by
      rw [Fin.sum_univ_eq_sum_range (f := fun j => rotHeightDiff α (phasePt α j) i.val)]
    rw [h1, h2, h3, h4]
  -- Step 3: Telescope `∑_{j=0}^{N-1} (g j - g (j + 1)) = g 0 - g N`.
  let g : ℕ → ℤ := fun j => ⌊(((i.val + 1 : ℤ) - (j : ℤ)) : ℝ) * α⌋
  have hterm : ∀ j : ℕ, rotHeightDiff α (phasePt α j) i.val = g j - g (j + 1) := by
    intro j
    unfold rotHeightDiff phasePt Int.fract
    set m : ℤ := ⌊-(j : ℝ) * α⌋
    have ha : -(j : ℝ) * α - (m : ℝ) + ((i.val + 1 : ℕ) : ℝ) * α =
        (((i.val + 1 : ℤ) - (j : ℤ)) : ℝ) * α - (m : ℝ) := by push_cast; ring
    have hb : -(j : ℝ) * α - (m : ℝ) + (i.val : ℝ) * α =
        (((i.val + 1 : ℤ) - ((j + 1 : ℕ) : ℤ)) : ℝ) * α - (m : ℝ) := by push_cast; ring
    rw [ha, hb, floor_sub_int, floor_sub_int]
    dsimp only [g]
    omega
  have htel : ∀ n : ℕ, ∑ j ∈ Finset.range n, (g j - g (j + 1)) = g 0 - g n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      omega
  rw [hsum_eq]
  have hcongr : ∑ j ∈ Finset.range N, rotHeightDiff α (phasePt α j) i.val =
      ∑ j ∈ Finset.range N, (g j - g (j + 1)) :=
    Finset.sum_congr rfl (fun j _ => hterm j)
  rw [hcongr, htel N]
  dsimp only [g]
  simp

/-- Width bounds from Equation `(tel)`: `d_i ∈ {a, a + 1}` where `a = ⌊N * α⌋`. -/
theorem rotTestWidth_bounds {N : ℕ} {α : ℝ} (hirr : Irrational α)
    (hα0 : 0 < α) (hα1 : α < 1 / 2) (i : Fin (N - 1)) :
    let a := Nat.floor ((N : ℝ) * α)
    a ≤ rotTestWidth N α i ∧ rotTestWidth N α i ≤ a + 1 := by
  intro a
  have htel := rotTestWidth_telescoping hirr hα0 hα1 i
  set A : ℝ := ((i.val + 1 : ℤ) : ℝ) * α
  set B : ℝ := (((i.val + 1 : ℤ) - (N : ℤ)) : ℝ) * α
  have hAB : A - B = (N : ℝ) * α := by dsimp only [A, B]; push_cast; ring
  have hb := floor_diff_bounds A B
  rw [hAB, ← htel] at hb
  have hNα_nn : 0 ≤ (N : ℝ) * α := mul_nonneg (Nat.cast_nonneg N) (le_of_lt hα0)
  have hfl_eq : (a : ℤ) = ⌊(N : ℝ) * α⌋ := by
    symm
    rw [Int.floor_eq_iff]
    exact ⟨by exact_mod_cast Nat.floor_le hNα_nn, by exact_mod_cast Nat.lt_floor_add_one ((N : ℝ) *
      α)⟩
  rw [← hfl_eq] at hb
  exact ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩

lemma rotTestWidth_dist_real {N : ℕ} {α : ℝ} (hirr : Irrational α)
    (hα0 : 0 < α) (hα1 : α < 1 / 2) (i : Fin (N - 1)) :
    |(rotTestWidth N α i : ℝ) - (N : ℝ) * α| < 1 := by
  have hN : 0 < N := by have := i.isLt; omega
  have hb := rotTestWidth_bounds hirr hα0 hα1 i
  have hNα_nn : 0 ≤ (N : ℝ) * α := mul_nonneg (Nat.cast_nonneg N) (le_of_lt hα0)
  have hne : (N : ℝ) * α ≠ (Nat.floor ((N : ℝ) * α) : ℝ) := by
    have h := irrational_mul_nat_ne_int hirr hN (Nat.floor ((N : ℝ) * α) : ℤ)
    push_cast at h
    exact h
  have hfl1 : (Nat.floor ((N : ℝ) * α) : ℝ) < (N : ℝ) * α :=
    lt_of_le_of_ne (Nat.floor_le hNα_nn) hne.symm
  have hfl2 : (N : ℝ) * α < (Nat.floor ((N : ℝ) * α) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hR1 : (Nat.floor ((N : ℝ) * α) : ℝ) ≤ (rotTestWidth N α i : ℝ) := by exact_mod_cast hb.1
  have hR2 : (rotTestWidth N α i : ℝ) ≤ (Nat.floor ((N : ℝ) * α) : ℝ) + 1 := by exact_mod_cast hb.2
  rw [abs_lt]
  constructor <;> linarith

/-- Distinct phase cells produce distinct length-`(N - 1)` rotation words! -/
theorem rotWord_ne_of_ne_idx {N : ℕ} {α : ℝ} (hirr : Irrational α)
    (hα0 : 0 < α) (hα1 : α < 1 / 2) {j₁ j₂ : Fin N} (hne : j₁ ≠ j₂) :
    rotWord N α (phasePt α j₁.val) ≠ rotWord N α (phasePt α j₂.val) := by
  have step : ∀ a b : Fin N, phasePt α a.val < phasePt α b.val →
      rotWord N α (phasePt α a.val) ≠ rotWord N α (phasePt α b.val) := by
    intro a b hab heq
    -- Sum `rotHeightDiff` over `0 ≤ i < b.val`: equals `⌊x + b * α⌋ - ⌊x⌋ = ⌊x + b * α⌋`.
    have htel : ∀ (x : ℝ) (n : ℕ), 0 ≤ x → x < 1 →
        ∑ i ∈ Finset.range n, rotHeightDiff α x i = ⌊x + (n : ℝ) * α⌋ := by
      intro x n hx0 hx1
      induction n with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul, add_zero]
        symm; rw [Int.floor_eq_iff]; norm_num; exact ⟨hx0, hx1⟩
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        unfold rotHeightDiff
        omega
    have hsum_eq : ∑ i ∈ Finset.range b.val, rotHeightDiff α (phasePt α a.val) i =
        ∑ i ∈ Finset.range b.val, rotHeightDiff α (phasePt α b.val) i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      have hiN : i < N - 1 := by have := b.isLt; omega
      rw [rotHeightDiff_eq_if_rotBit hα0 hα1, rotHeightDiff_eq_if_rotBit hα0 hα1]
      have hbit : rotBit α (phasePt α a.val) i = rotBit α (phasePt α b.val) i :=
        congrFun heq ⟨i, hiN⟩
      rw [hbit]
    rw [htel _ _ (phasePt_nonneg α a.val) (phasePt_lt_one α a.val),
        htel _ _ (phasePt_nonneg α b.val) (phasePt_lt_one α b.val)] at hsum_eq
    -- `phasePt α b.val + b.val * α` is an exact integer `M`, while `phasePt α a.val + b.val * α <
    -- M`.
    set M : ℤ := -⌊-(b.val : ℝ) * α⌋
    have hMb : phasePt α b.val + (b.val : ℝ) * α = (M : ℝ) := by
      unfold phasePt Int.fract; dsimp only [M]; push_cast; ring
    have hfl_b : ⌊phasePt α b.val + (b.val : ℝ) * α⌋ = M := by
      rw [hMb, Int.floor_intCast]
    have hfl_a : ⌊phasePt α a.val + (b.val : ℝ) * α⌋ < M := by
      have hlt : phasePt α a.val + (b.val : ℝ) * α < (M : ℝ) := by linarith
      have hle := Int.floor_le (phasePt α a.val + (b.val : ℝ) * α)
      have : ((⌊phasePt α a.val + (b.val : ℝ) * α⌋ : ℤ) : ℝ) < (M : ℝ) := lt_of_le_of_lt hle hlt
      exact_mod_cast this
    omega
  rcases lt_trichotomy (phasePt α j₁.val) (phasePt α j₂.val) with hlt | heq | hgt
  · exact step j₁ j₂ hlt
  · exact False.elim (hne (Fin.ext (phasePt_injective hirr heq)))
  · exact (step j₂ j₁ hgt).symm

/-- Every intercept `x ∈ [0, 1)` belongs to some cell `j : Fin N` and produces the exact same
    bits `rotBit α x i = rotBit α (phasePt α j.val) i` for all `i < N - 1`. -/
theorem exists_cell_equiv {N : ℕ} (hN : 0 < N) {α : ℝ} (hirr : Irrational α)
    (hα0 : 0 < α) (hα1 : α < 1 / 2) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∃ j : Fin N, ∀ i : Fin (N - 1), rotBit α x i.val = rotBit α (phasePt α j.val) i.val := by
  let S : Finset (Fin N) := Finset.univ.filter (fun m => phasePt α m.val ≤ x)
  have hS_ne : S.Nonempty :=
    ⟨⟨0, hN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [phasePt_zero]; exact hx0⟩⟩
  -- Pick the cell `j ∈ S` maximizing `phasePt α j.val`.
  have hmax : ∃ j ∈ S, ∀ m ∈ S, phasePt α m.val ≤ phasePt α j.val := by
    rcases Finset.exists_max_image S (fun m => phasePt α m.val) hS_ne with ⟨j, hj, hmax⟩
    exact ⟨j, hj, hmax⟩
  rcases hmax with ⟨j, hjS, hjmax⟩
  rw [Finset.mem_filter] at hjS
  have hj_le_x : phasePt α j.val ≤ x := hjS.2
  have hsame_le : ∀ m : Fin N, phasePt α m.val ≤ x ↔ phasePt α m.val ≤ phasePt α j.val := by
    intro m
    constructor
    · intro hm
      exact hjmax m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩)
    · intro hm
      exact le_trans hm hj_le_x
  have hsame_lt : ∀ m : Fin N, x < phasePt α m.val ↔ phasePt α j.val < phasePt α m.val := by
    intro m
    rw [← not_le, ← not_le]
    exact not_congr (hsame_le m)
  refine ⟨j, fun i => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [rotBit_iff_cyclic hirr hα0 hα1 hx0 hx1 i.val,
      rotBit_iff_cyclic hirr hα0 hα1 (phasePt_nonneg α j.val) (phasePt_lt_one α j.val) i.val]
  have h1 := hsame_le ⟨i.val + 1, by omega⟩
  have h2 := hsame_lt ⟨i.val, by omega⟩
  split_ifs <;> tauto

end RotationSearch

end

end Papers.circle_search
