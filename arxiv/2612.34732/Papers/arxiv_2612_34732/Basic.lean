/-
Copyright (c) 2026 WEIWENLAN. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WEIWENLAN
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgii Khaziev, "A Sharp Bound on the
   Palindromic Length of Factors and Binary Extremal Words", arXiv:2612.34732 (v1),
   https://arxiv.org/abs/2612.34732.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2612_34732.Defs
import Mathlib.Logic.Function.Basic

/-!
# Basic properties of palindromic length

Elementary facts used throughout the paper: existence of optimal factorizations, subadditivity
of `PL`, invariance of `PL` under reversal and under relabelling by an injective map, and the
characterizations of `P`, `F`, `P⁻` as maxima over prefixes and factors. Also: prefixes and
factors of infinite words.
-/

public section

namespace Papers.arxiv_2612_34732

variable {α β : Type*}

/-! ### Palindromic factorizations and `PL` -/

theorem isPalFactorization_singletons (w : List α) :
    IsPalFactorization w (w.map fun a => [a]) := by
  refine ⟨?_, fun p hp => ?_⟩
  · induction w with
    | nil => rfl
    | cons a w ih => simp [ih]
  · obtain ⟨a, -, rfl⟩ := List.mem_map.mp hp
    exact ⟨List.cons_ne_nil a [], List.Palindrome.of_reverse_eq rfl⟩

theorem PL_le_length_of {w : List α} {ps : List (List α)} (h : IsPalFactorization w ps) :
    PL w ≤ ps.length :=
  Nat.sInf_le ⟨ps, h, rfl⟩

/-- An optimal palindromic factorization exists. -/
theorem exists_isPalFactorization_length_eq_PL (w : List α) :
    ∃ ps, IsPalFactorization w ps ∧ ps.length = PL w :=
  Nat.sInf_mem (s := {k | ∃ ps, IsPalFactorization w ps ∧ ps.length = k})
    ⟨_, _, isPalFactorization_singletons w, rfl⟩

@[simp] theorem PL_nil : PL ([] : List α) = 0 :=
  Nat.eq_zero_of_le_zero (PL_le_length_of (w := []) (ps := []) ⟨rfl, by simp⟩)

theorem PL_le_length (w : List α) : PL w ≤ w.length := by
  simpa using PL_le_length_of (isPalFactorization_singletons w)

theorem IsPalFactorization.append {x y : List α} {xs ys : List (List α)}
    (hx : IsPalFactorization x xs) (hy : IsPalFactorization y ys) :
    IsPalFactorization (x ++ y) (xs ++ ys) := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  refine ⟨by rw [List.flatten_append, hx1, hy1], fun p hp => ?_⟩
  rcases List.mem_append.mp hp with h | h
  · exact hx2 p h
  · exact hy2 p h

/-- Subadditivity of palindromic length. -/
theorem PL_append_le (x y : List α) : PL (x ++ y) ≤ PL x + PL y := by
  obtain ⟨xs, hx, hxl⟩ := exists_isPalFactorization_length_eq_PL x
  obtain ⟨ys, hy, hyl⟩ := exists_isPalFactorization_length_eq_PL y
  calc PL (x ++ y) ≤ (xs ++ ys).length := PL_le_length_of (hx.append hy)
    _ = PL x + PL y := by rw [List.length_append, hxl, hyl]

theorem PL_le_one_of_palindrome {p : List α} (hp : p.Palindrome) : PL p ≤ 1 := by
  rcases eq_or_ne p [] with rfl | hne
  · simp
  · refine PL_le_length_of (ps := [p]) ⟨by simp, fun q hq => ?_⟩
    obtain rfl := List.mem_singleton.mp hq
    exact ⟨hne, hp⟩

theorem PL_pos {w : List α} (hw : w ≠ []) : 0 < PL w := by
  obtain ⟨ps, ⟨hflat, -⟩, hlen⟩ := exists_isPalFactorization_length_eq_PL w
  rcases ps with _ | ⟨p, ps⟩
  · exact absurd (hflat.symm.trans List.flatten_nil) hw
  · rw [← hlen]
    exact Nat.succ_pos _

/-- A concatenation of `k` palindromes (possibly empty) has palindromic length at most `k`. -/
theorem PL_flatten_le {ps : List (List α)} (h : ∀ p ∈ ps, p.Palindrome) :
    PL ps.flatten ≤ ps.length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.flatten_cons, List.length_cons]
    have h1 := PL_le_one_of_palindrome (h p (by simp))
    have h2 := ih fun q hq => h q (List.mem_cons_of_mem p hq)
    have h3 := PL_append_le p ps.flatten
    omega

theorem palindrome_of_length_le_one {l : List α} (h : l.length ≤ 1) : l.Palindrome := by
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
  · exact List.Palindrome.nil
  · exact List.Palindrome.singleton a
  · simp at h

theorem IsPalFactorization.reverse {w : List α} {ps : List (List α)}
    (h : IsPalFactorization w ps) :
    IsPalFactorization w.reverse (ps.map List.reverse).reverse := by
  obtain ⟨hflat, hmem⟩ := h
  refine ⟨by rw [← hflat, List.reverse_flatten], fun q hq => ?_⟩
  rw [List.mem_reverse, List.mem_map] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  obtain ⟨hne, hpal⟩ := hmem p hp
  refine ⟨by simpa using hne, ?_⟩
  rw [hpal.reverse_eq]
  exact hpal

theorem PL_reverse_le (w : List α) : PL w.reverse ≤ PL w := by
  obtain ⟨ps, h, hl⟩ := exists_isPalFactorization_length_eq_PL w
  calc PL w.reverse ≤ _ := PL_le_length_of h.reverse
    _ = PL w := by rw [List.length_reverse, List.length_map, hl]

/-- Reversal preserves palindromic length. -/
@[simp] theorem PL_reverse (w : List α) : PL w.reverse = PL w :=
  le_antisymm (PL_reverse_le w) (by simpa using PL_reverse_le w.reverse)

theorem IsPalFactorization.map (f : α → β) {w : List α} {ps : List (List α)}
    (h : IsPalFactorization w ps) : IsPalFactorization (w.map f) (ps.map (List.map f)) := by
  obtain ⟨hflat, hmem⟩ := h
  refine ⟨by rw [← hflat, List.map_flatten], fun q hq => ?_⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  obtain ⟨hne, hpal⟩ := hmem p hp
  exact ⟨by simpa using hne, hpal.map f⟩

theorem PL_map_le (f : α → β) (w : List α) : PL (w.map f) ≤ PL w := by
  obtain ⟨ps, h, hl⟩ := exists_isPalFactorization_length_eq_PL w
  calc PL (w.map f) ≤ _ := PL_le_length_of (h.map f)
    _ = PL w := by rw [List.length_map, hl]

/-- Relabelling by an injective map preserves palindromic length. -/
theorem PL_map_of_injective {f : α → β} (hf : Function.Injective f) (w : List α) :
    PL (w.map f) = PL w := by
  rcases w with _ | ⟨a, w'⟩
  · simp
  · have : Nonempty α := ⟨a⟩
    refine le_antisymm (PL_map_le f _) ?_
    have h := PL_map_le (Function.invFun f) ((a :: w').map f)
    rwa [List.map_map, Function.invFun_comp hf, List.map_id] at h

/-! ### `P`, `F` and `P⁻` -/

theorem PL_take_le_P (w : List α) {j : ℕ} (hj : j ≤ w.length) : PL (w.take j) ≤ P w :=
  Finset.le_sup (f := fun j => PL (w.take j)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

theorem P_le_iff {w : List α} {x : ℕ} : P w ≤ x ↔ ∀ j ≤ w.length, PL (w.take j) ≤ x := by
  rw [P, Finset.sup_le_iff]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

theorem PL_le_P (w : List α) : PL w ≤ P w := by
  simpa using PL_take_le_P w le_rfl

/-- The maximum defining `P(w)` is attained. -/
theorem exists_PL_take_eq_P (w : List α) : ∃ j ≤ w.length, PL (w.take j) = P w := by
  obtain ⟨j, hj, hmax⟩ := Finset.exists_mem_eq_sup (Finset.range (w.length + 1))
    ⟨0, by simp⟩ fun j => PL (w.take j)
  exact ⟨j, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), hmax.symm⟩

theorem one_le_P {w : List α} (hw : w ≠ []) : 1 ≤ P w :=
  (PL_pos hw).trans_le (PL_le_P w)

theorem PL_le_P_of_isPrefix {v w : List α} (h : v <+: w) : PL v ≤ P w := by
  rw [List.prefix_iff_eq_take.mp h]
  exact PL_take_le_P w h.length_le

theorem P_take_le (w : List α) (j : ℕ) : P (w.take j) ≤ P w :=
  P_le_iff.mpr fun k _ => PL_le_P_of_isPrefix ((List.take_prefix k _).trans (List.take_prefix j w))

theorem PL_take_le_Pminus (v : List α) {j : ℕ} (hj : j < v.length) :
    PL (v.take j) ≤ Pminus v :=
  Finset.le_sup (f := fun j => PL (v.take j)) (Finset.mem_range.mpr hj)

theorem Pminus_le_iff {v : List α} {x : ℕ} : Pminus v ≤ x ↔ ∀ j < v.length, PL (v.take j) ≤ x := by
  rw [Pminus, Finset.sup_le_iff]
  simp only [Finset.mem_range]

theorem Pminus_le_P (v : List α) : Pminus v ≤ P v :=
  Pminus_le_iff.mpr fun _ hj => PL_take_le_P v hj.le

theorem PL_slice_le_F (w : List α) {i j : ℕ} (hi : i ≤ w.length) (hj : j ≤ w.length) :
    PL (slice w i j) ≤ F w :=
  Finset.le_sup (f := fun ij : ℕ × ℕ => PL (slice w ij.fst ij.snd)) (b := (i, j))
    (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi),
      Finset.mem_range.mpr (Nat.lt_succ_of_le hj)⟩)

theorem F_le_iff {w : List α} {x : ℕ} :
    F w ≤ x ↔ ∀ i ≤ w.length, ∀ j ≤ w.length, PL (slice w i j) ≤ x := by
  rw [F, Finset.sup_le_iff]
  constructor
  · intro h i hi j hj
    exact h (i, j) (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi),
      Finset.mem_range.mpr (Nat.lt_succ_of_le hj)⟩)
  · rintro h ⟨i, j⟩ hij
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
    exact h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) j
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

theorem PL_le_F_of_isInfix {v w : List α} (h : v <:+: w) : PL v ≤ F w := by
  obtain ⟨s, t, rfl⟩ := h
  have hsl : slice (s ++ v ++ t) s.length (s.length + v.length) = v := by
    rw [slice, List.take_left' (List.length_append ..), List.drop_left]
  have h := PL_slice_le_F (s ++ v ++ t) (i := s.length) (j := s.length + v.length)
    (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
  rwa [hsl] at h

theorem slice_eq_nil_of_le (w : List α) {i j : ℕ} (h : j ≤ i) : slice w i j = [] :=
  List.drop_eq_nil_of_le ((List.length_take_le _ _).trans h)

/-! ### Relabelling -/

theorem P_map {f : α → β} (hf : Function.Injective f) (w : List α) : P (w.map f) = P w := by
  simp only [P, List.length_map, ← List.map_take, PL_map_of_injective hf]

theorem Pminus_map {f : α → β} (hf : Function.Injective f) (w : List α) :
    Pminus (w.map f) = Pminus w := by
  simp only [Pminus, List.length_map, ← List.map_take, PL_map_of_injective hf]

theorem F_map {f : α → β} (hf : Function.Injective f) (w : List α) : F (w.map f) = F w := by
  simp only [F, slice, List.length_map, ← List.map_take, ← List.map_drop,
    PL_map_of_injective hf]

/-! ### Prefixes and factors of infinite words -/

@[simp] theorem length_pre (u : ℕ → α) (j : ℕ) : (pre u j).length = j := by
  simp [pre]

@[simp] theorem length_fac (u : ℕ → α) (i j : ℕ) : (fac u i j).length = j - i := by
  simp [fac]

theorem pre_add (u : ℕ → α) (i m : ℕ) : pre u (i + m) = pre u i ++ fac u i (i + m) := by
  rw [pre, List.range_add, List.map_append, List.map_map, pre, fac, Nat.add_sub_cancel_left]
  rfl

theorem pre_eq_append_fac (u : ℕ → α) {i j : ℕ} (h : i ≤ j) :
    pre u j = pre u i ++ fac u i j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  exact pre_add u i m

theorem take_pre (u : ℕ → α) {k j : ℕ} (h : k ≤ j) : (pre u j).take k = pre u k := by
  rw [pre, ← List.map_take, List.take_range, Nat.min_eq_left h, pre]

theorem drop_pre (u : ℕ → α) (i j : ℕ) : (pre u j).drop i = fac u i j := by
  rcases le_or_gt i j with h | h
  · rw [pre_eq_append_fac u h, List.drop_left' (length_pre u i)]
  · rw [List.drop_eq_nil_of_le (by simp only [length_pre]; omega), fac,
      Nat.sub_eq_zero_of_le h.le, List.range_zero, List.map_nil]

theorem slice_pre (u : ℕ → α) (i j : ℕ) : slice (pre u j) i j = fac u i j := by
  rw [slice, List.take_of_length_le (length_pre u j).le, drop_pre]

theorem getElem_pre (u : ℕ → α) {j k : ℕ} (hk : k < (pre u j).length) : (pre u j)[k] = u k := by
  simp [pre]

theorem getElem_fac (u : ℕ → α) {i j k : ℕ} (hk : k < (fac u i j).length) :
    (fac u i j)[k] = u (i + k) := by
  simp [fac]

theorem PL_pre_le_Pinf (u : ℕ → α) (j : ℕ) : (PL (pre u j) : ℕ∞) ≤ Pinf u :=
  le_iSup (fun j => (PL (pre u j) : ℕ∞)) j

theorem PL_fac_le_Finf (u : ℕ → α) (i j : ℕ) : (PL (fac u i j) : ℕ∞) ≤ Finf u :=
  le_iSup₂ (f := fun i j => (PL (fac u i j) : ℕ∞)) i j

/-- Every prefix of `u[0:j]` is a prefix of `u`, so `P(u[0:j]) ≤ P(u)`. -/
theorem P_pre_le_Pinf (u : ℕ → α) (j : ℕ) : (P (pre u j) : ℕ∞) ≤ Pinf u := by
  obtain ⟨k, hk, hkeq⟩ := exists_PL_take_eq_P (pre u j)
  rw [← hkeq, take_pre u (by simpa using hk)]
  exact PL_pre_le_Pinf u k

end Papers.arxiv_2612_34732
