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

public import Papers.arxiv_2612_34732.Recurrence
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Palindromic length in words of period six (Section 3.2)

For a binary block `s` of length six, `D s j = PL(s^ω[0:j])` and `L_s(j)` is
`Lpre (cyc s) j`. For the four blocks `s₁ = 010110`, `s₂ = 001101`, `s₃ = 100101`,
`s₄ = 101100` we prove:

* `no_palindrome_five_six`: `s^ω` has no palindromic factor of length five or six;
* `length_le_four_of_palindrome`: every palindromic factor of `s^ω` has length at most four,
  so `L_s(j) ⊆ {1, 2, 3, 4}` and `L_s(j + 6) = L_s(j)` for `j ≥ 4`;
* `table2_s₁`, …, `table2_s₄`: the values of Table 2 (`D_s(j)`, `0 ≤ j ≤ 33`), checked with
  the verified evaluator of Eq. (1);
* `D_add_six`: `D_s(j + 6) = D_s(j) + 2` for `j ≥ 24`;
* `D_closed_s₁₂`, `D_closed_s₃₄`: Eq. (2), `D_s(6h + r) = 2h + c_s(r)` for `h ≥ 4`;
* `D_le_eight`: the values below index `24` are at most `8`;
* `P_pre_eq_D`: Eq. (3), `P(s^ω[0:j]) = D_s(j)` for `j ≥ 24`.
-/

public section

namespace Papers.arxiv_2612_34732

/-! ### Periodic binary words -/

/-- The right-infinite periodic word `s^ω` (for a nonempty block `s`; `0` is a dummy default
for the empty block, which is never used). -/
@[expose] def cyc (s : List (Fin 2)) (i : ℕ) : Fin 2 :=
  s.getD (i % s.length) 0

/-- `s₁ = 010110`. -/
@[expose] def s₁ : List (Fin 2) := [0, 1, 0, 1, 1, 0]
/-- `s₂ = 001101`. -/
@[expose] def s₂ : List (Fin 2) := [0, 0, 1, 1, 0, 1]
/-- `s₃ = 100101`. -/
@[expose] def s₃ : List (Fin 2) := [1, 0, 0, 1, 0, 1]
/-- `s₄ = 101100`. -/
@[expose] def s₄ : List (Fin 2) := [1, 0, 1, 1, 0, 0]

/-- The four blocks of Section 3.2. -/
@[expose] def blocks : List (List (Fin 2)) := [s₁, s₂, s₃, s₄]

/-- `D_s(j) = PL(s^ω[0:j])`. -/
@[expose] noncomputable def D (s : List (Fin 2)) (j : ℕ) : ℕ :=
  PL (pre (cyc s) j)

theorem mem_blocks {s : List (Fin 2)} (hs : s ∈ blocks) : s = s₁ ∨ s = s₂ ∨ s = s₃ ∨ s = s₄ := by
  simpa only [blocks, List.mem_cons, List.not_mem_nil, or_false] using hs

theorem length_of_mem_blocks {s : List (Fin 2)} (hs : s ∈ blocks) : s.length = 6 := by
  rcases mem_blocks hs with rfl | rfl | rfl | rfl <;> rfl

theorem cyc_add_six {s : List (Fin 2)} (hs : s.length = 6) (i : ℕ) :
    cyc s (i + 6) = cyc s i := by
  rw [cyc, cyc, hs, Nat.add_mod_right]

theorem cyc_mod {s : List (Fin 2)} (hs : s.length = 6) (i : ℕ) :
    cyc s i = cyc s (i % 6) := by
  rw [cyc, cyc, hs, Nat.mod_mod]

theorem fac_add_six {s : List (Fin 2)} (hs : s.length = 6) (i j : ℕ) :
    fac (cyc s) (i + 6) (j + 6) = fac (cyc s) i j := by
  rw [fac, fac, Nat.add_sub_add_right]
  refine List.map_congr_left fun k _ => ?_
  rw [Nat.add_right_comm, cyc_add_six hs]

theorem fac_mod {s : List (Fin 2)} (hs : s.length = 6) (i ℓ : ℕ) :
    fac (cyc s) i (i + ℓ) = fac (cyc s) (i % 6) (i % 6 + ℓ) := by
  rw [fac, fac, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  refine List.map_congr_left fun k _ => ?_
  rw [cyc_mod hs, cyc_mod hs (i % 6 + k)]
  congr 1
  omega

/-! ### Palindromic factors -/

theorem palindrome_iff_getElem {α : Type*} {l : List α} :
    l.Palindrome ↔ ∀ t (ht : t < l.length), l[l.length - 1 - t] = l[t] := by
  rw [List.Palindrome.iff_reverse_eq, List.ext_getElem_iff]
  constructor
  · rintro ⟨-, h⟩ t ht
    have := h t (by rwa [List.length_reverse]) ht
    rwa [List.getElem_reverse] at this
  · intro h
    refine ⟨List.length_reverse, fun t h1 h2 => ?_⟩
    rw [List.getElem_reverse]
    exact h t h2

theorem fac_palindrome_iff {α : Type*} (u : ℕ → α) (i ℓ : ℕ) :
    (fac u i (i + ℓ)).Palindrome ↔ ∀ t < ℓ, u (i + (ℓ - 1 - t)) = u (i + t) := by
  rw [palindrome_iff_getElem]
  constructor
  · intro h t ht
    have := h t (by rw [length_fac]; omega)
    simpa only [getElem_fac, length_fac, Nat.add_sub_cancel_left] using this
  · intro h t ht
    have := h t (by rw [length_fac] at ht; omega)
    simpa only [getElem_fac, length_fac, Nat.add_sub_cancel_left] using this

/-- The central factor of length `ℓ'` of a palindrome of length `2d + ℓ'` is a palindrome. -/
theorem fac_palindrome_center {α : Type*} (u : ℕ → α) {i d ℓ' : ℕ}
    (h : (fac u i (i + (2 * d + ℓ'))).Palindrome) : (fac u (i + d) (i + d + ℓ')).Palindrome := by
  rw [fac_palindrome_iff] at h ⊢
  intro t ht
  have := h (d + t) (by omega)
  rwa [show i + (2 * d + ℓ' - 1 - (d + t)) = i + d + (ℓ' - 1 - t) by omega,
    ← Nat.add_assoc] at this

/-- None of the four periodic words contains a palindrome of length five or six (checked at
the six starting positions modulo six). -/
theorem no_palindrome_five_six {s : List (Fin 2)} (hs : s ∈ blocks) (i : ℕ) :
    ¬ (fac (cyc s) i (i + 5)).Palindrome ∧ ¬ (fac (cyc s) i (i + 6)).Palindrome := by
  rw [fac_mod (length_of_mem_blocks hs) i 5, fac_mod (length_of_mem_blocks hs) i 6]
  have key : ∀ s ∈ blocks, ∀ r < 6,
      ¬ (fac (cyc s) r (r + 5)).Palindrome ∧ ¬ (fac (cyc s) r (r + 6)).Palindrome := by
    decide +kernel
  exact key s hs (i % 6) (Nat.mod_lt i (by norm_num))

/-- Every palindromic factor `s^ω[i:j]` has length at most four: a longer palindrome would
contain a central palindrome of length five or six. -/
theorem length_le_four_of_palindrome {s : List (Fin 2)} (hs : s ∈ blocks) {i j : ℕ}
    (hij : i ≤ j) (h : (fac (cyc s) i j).Palindrome) : j - i ≤ 4 := by
  by_contra hlt
  obtain ⟨ℓ, rfl⟩ := Nat.exists_eq_add_of_le hij
  have hℓ : i + ℓ - i = ℓ := by omega
  rw [hℓ] at hlt
  have hsplit : ℓ = 2 * ((ℓ - 5) / 2) + (ℓ - 2 * ((ℓ - 5) / 2)) := by omega
  rw [hsplit] at h
  have hc := fac_palindrome_center (cyc s) h
  obtain ⟨h5, h6⟩ := no_palindrome_five_six hs (i + (ℓ - 5) / 2)
  rcases (show ℓ - 2 * ((ℓ - 5) / 2) = 5 ∨ ℓ - 2 * ((ℓ - 5) / 2) = 6 by omega) with h' | h'
  · rw [h'] at hc
    exact h5 hc
  · rw [h'] at hc
    exact h6 hc

/-- `L_s(j) ⊆ {1, 2, 3, 4}`. -/
theorem Lpre_subset {s : List (Fin 2)} (hs : s ∈ blocks) (j : ℕ) :
    Lpre (cyc s) j ⊆ {1, 2, 3, 4} := by
  rintro ℓ ⟨h1, h2, h3⟩
  have := length_le_four_of_palindrome hs (Nat.sub_le j ℓ) h3
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
    (by omega : ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3 ∨ ℓ = 4)

/-- `L_s(j + 6) = L_s(j)` for `j ≥ 4`. -/
theorem Lpre_add_six {s : List (Fin 2)} (hs : s ∈ blocks) {j : ℕ} (hj : 4 ≤ j) :
    Lpre (cyc s) (j + 6) = Lpre (cyc s) j := by
  ext ℓ
  constructor
  · rintro ⟨h1, h2, h3⟩
    have := length_le_four_of_palindrome hs (Nat.sub_le _ ℓ) h3
    rw [show j + 6 - ℓ = j - ℓ + 6 by omega, fac_add_six (length_of_mem_blocks hs)] at h3
    exact ⟨h1, by omega, h3⟩
  · rintro ⟨h1, h2, h3⟩
    have := length_le_four_of_palindrome hs (Nat.sub_le _ ℓ) h3
    refine ⟨h1, by omega, ?_⟩
    rw [show j + 6 - ℓ = j - ℓ + 6 by omega, fac_add_six (length_of_mem_blocks hs)]
    exact h3

/-- **Eq. (1)** for `D_s`: `D_s(0) = 0` and `D_s(j) = 1 + min_{ℓ ∈ L_s(j)} D_s(j - ℓ)` for
`j ≥ 1`. -/
theorem D_recurrence (s : List (Fin 2)) :
    D s 0 = 0 ∧ ∀ j, 1 ≤ j → IsLeast ((fun ℓ => 1 + D s (j - ℓ)) '' Lpre (cyc s) j) (D s j) :=
  PL_pre_eq_one_add_min (cyc s)

/-! ### Table 2 -/

theorem map_D_eq_table (s : List (Fin 2)) (J : ℕ) :
    (List.range (J + 1)).map (D s) = table (pre (cyc s) J) := by
  rw [table_eq, length_pre]
  refine List.map_congr_left fun j hj => ?_
  rw [D, take_pre _ (Nat.lt_succ_iff.mp (List.mem_range.mp hj))]

/-- **Table 2**, column `010110`: `D_{s₁}(0), …, D_{s₁}(33)`. -/
theorem table2_s₁ : (List.range 34).map (D s₁) =
    [0, 1, 2, 1, 2, 2, 3, 3, 3, 4, 4, 5, 4, 5, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 8, 9, 9, 9,
      10, 10, 10, 11, 11, 11] := by
  rw [map_D_eq_table]
  decide +kernel

/-- **Table 2**, column `001101`: `D_{s₂}(0), …, D_{s₂}(33)`. -/
theorem table2_s₂ : (List.range 34).map (D s₂) =
    [0, 1, 1, 2, 2, 2, 3, 3, 4, 3, 4, 4, 4, 5, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 8, 9, 9, 9,
      10, 10, 10, 11, 11, 11] := by
  rw [map_D_eq_table]
  decide +kernel

/-- **Table 2**, column `100101`: `D_{s₃}(0), …, D_{s₃}(33)`. -/
theorem table2_s₃ : (List.range 34).map (D s₃) =
    [0, 1, 2, 2, 1, 2, 3, 3, 2, 3, 4, 3, 4, 4, 5, 5, 5, 6, 6, 7, 6, 7, 7, 7, 8, 8, 8, 9, 9, 9,
      10, 10, 10, 11] := by
  rw [map_D_eq_table]
  decide +kernel

/-- **Table 2**, column `101100`: `D_{s₄}(0), …, D_{s₄}(33)`. -/
theorem table2_s₄ : (List.range 34).map (D s₄) =
    [0, 1, 2, 1, 2, 2, 3, 2, 3, 4, 4, 3, 4, 5, 4, 5, 5, 6, 6, 6, 7, 7, 8, 7, 8, 8, 8, 9, 9, 9,
      10, 10, 10, 11] := by
  rw [map_D_eq_table]
  decide +kernel

theorem D_eq_getD {s : List (Fin 2)} {L : List ℕ} (h : (List.range 34).map (D s) = L)
    {j : ℕ} (hj : j < 34) : D s j = L.getD j 0 := by
  rw [← h, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
    Option.map_some, Option.getD_some]

/-- The facts read off Table 2 that are used below, for a row `L`. -/
theorem table2_facts_of {s : List (Fin 2)} {L : List ℕ} (h : (List.range 34).map (D s) = L)
    (h1 : ∀ j < 4, L.getD (j + 30) 0 = L.getD (j + 24) 0 + 2)
    (h2 : ∀ j < 6, L.getD (j + 24) 0 ≤ L.getD (j + 25) 0)
    (h3 : ∀ j < 24, L.getD j 0 ≤ 8) (h4 : L.getD 24 0 = 8) :
    (∀ j, 24 ≤ j → j ≤ 27 → D s (j + 6) = D s j + 2) ∧
      (∀ j, 24 ≤ j → j ≤ 29 → D s j ≤ D s (j + 1)) ∧ (∀ j < 24, D s j ≤ 8) ∧ D s 24 = 8 := by
  refine ⟨fun j hj1 hj2 => ?_, fun j hj1 hj2 => ?_, fun j hj => ?_, ?_⟩
  · have := h1 (j - 24) (by omega)
    rw [show j - 24 + 30 = j + 6 by omega, show j - 24 + 24 = j by omega] at this
    rwa [D_eq_getD h (by omega), D_eq_getD h (by omega)]
  · have := h2 (j - 24) (by omega)
    rw [show j - 24 + 25 = j + 1 by omega, show j - 24 + 24 = j by omega] at this
    rwa [D_eq_getD h (by omega), D_eq_getD h (by omega)]
  · rw [D_eq_getD h (by omega)]
    exact h3 j hj
  · rw [D_eq_getD h (by omega)]
    exact h4

theorem table2_facts {s : List (Fin 2)} (hs : s ∈ blocks) :
    (∀ j, 24 ≤ j → j ≤ 27 → D s (j + 6) = D s j + 2) ∧
      (∀ j, 24 ≤ j → j ≤ 29 → D s j ≤ D s (j + 1)) ∧ (∀ j < 24, D s j ≤ 8) ∧ D s 24 = 8 := by
  rcases mem_blocks hs with rfl | rfl | rfl | rfl
  · exact table2_facts_of table2_s₁ (by decide) (by decide) (by decide) (by decide)
  · exact table2_facts_of table2_s₂ (by decide) (by decide) (by decide) (by decide)
  · exact table2_facts_of table2_s₃ (by decide) (by decide) (by decide) (by decide)
  · exact table2_facts_of table2_s₄ (by decide) (by decide) (by decide) (by decide)

/-! ### The shift `D_s(j + 6) = D_s(j) + 2` and Eqs. (2), (3) -/

theorem D_le_of_palindrome (s : List (Fin 2)) {k j : ℕ} (hkj : k ≤ j)
    (h : (fac (cyc s) k j).Palindrome) : D s j ≤ 1 + D s k := by
  have := PL_le_one_add_PL_take (w := pre (cyc s) j) (k := k) (by rw [drop_pre]; exact h)
  rwa [take_pre _ hkj] at this

theorem exists_D_eq (s : List (Fin 2)) {j : ℕ} (hj : 1 ≤ j) :
    ∃ k < j, (fac (cyc s) k j).Palindrome ∧ D s j = 1 + D s k := by
  have hne : pre (cyc s) j ≠ [] := List.ne_nil_of_length_pos (by rw [length_pre]; omega)
  obtain ⟨k, hk, hpal, heq⟩ := exists_PL_eq_one_add_PL_take hne
  rw [length_pre] at hk
  rw [drop_pre] at hpal
  rw [take_pre _ hk.le] at heq
  exact ⟨k, hk, hpal, heq⟩

/-- `D_s(j + 6) = D_s(j) + 2` for `j ≥ 24` (Table 2 gives `24 ≤ j ≤ 27`; the induction uses
Eq. (1), the periodicity of `L_s` and the bound four on palindrome lengths). -/
theorem D_add_six {s : List (Fin 2)} (hs : s ∈ blocks) :
    ∀ j, 24 ≤ j → D s (j + 6) = D s j + 2 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj
  obtain ⟨hbase, -, -, -⟩ := table2_facts hs
  rcases le_or_gt j 27 with hj' | hj'
  · exact hbase j hj hj'
  have hlen := length_of_mem_blocks hs
  refine le_antisymm ?_ ?_
  · obtain ⟨k, hk, hpal, heq⟩ := exists_D_eq s (j := j) (by omega)
    have h4 := length_le_four_of_palindrome hs hk.le hpal
    have h1 := D_le_of_palindrome s (k := k + 6) (j := j + 6) (by omega)
      (by rw [fac_add_six hlen]; exact hpal)
    have h2 := ih k hk (by omega)
    omega
  · obtain ⟨k', hk', hpal, heq⟩ := exists_D_eq s (j := j + 6) (by omega)
    have h4 := length_le_four_of_palindrome hs hk'.le hpal
    obtain ⟨k, rfl⟩ : ∃ k, k' = k + 6 := ⟨k' - 6, by omega⟩
    rw [fac_add_six hlen] at hpal
    have h1 := D_le_of_palindrome s (k := k) (j := j) (by omega) hpal
    have h2 := ih k (by omega) (by omega)
    omega

/-- Closed form from a base period: if `D_s(24 + r) = 8 + c(r)` for `r < 6`, then
`D_s(6h + r) = 2h + c(r)` for all `h ≥ 4`. -/
theorem D_closed_of_base {s : List (Fin 2)} (hs : s ∈ blocks) (c : List ℕ)
    (hbase : ∀ r < 6, D s (24 + r) = 8 + c.getD r 0) {h : ℕ} (hh : 4 ≤ h) {r : ℕ}
    (hr : r < 6) : D s (6 * h + r) = 2 * h + c.getD r 0 := by
  induction h, hh using Nat.le_induction with
  | base => exact hbase r hr
  | succ h hh ih =>
    rw [show 6 * (h + 1) + r = 6 * h + r + 6 by ring, D_add_six hs _ (by omega), ih]
    ring

/-- **Eq. (2)** for `s₁` and `s₂`: `D_s(6h + r) = 2h + c(r)` with `c = (0, 1, 1, 1, 2, 2)`,
for `h ≥ 4` and `0 ≤ r < 6`. -/
theorem D_closed_s₁₂ {s : List (Fin 2)} (hs : s = s₁ ∨ s = s₂) {h r : ℕ} (hh : 4 ≤ h)
    (hr : r < 6) : D s (6 * h + r) = 2 * h + [0, 1, 1, 1, 2, 2].getD r 0 := by
  rcases hs with rfl | rfl
  · refine D_closed_of_base (by decide) _ (fun r hr => ?_) hh hr
    rw [D_eq_getD table2_s₁ (by omega)]
    interval_cases r <;> rfl
  · refine D_closed_of_base (by decide) _ (fun r hr => ?_) hh hr
    rw [D_eq_getD table2_s₂ (by omega)]
    interval_cases r <;> rfl

/-- **Eq. (2)** for `s₃` and `s₄`: `D_s(6h + r) = 2h + c(r)` with `c = (0, 0, 0, 1, 1, 1)`,
for `h ≥ 4` and `0 ≤ r < 6`. -/
theorem D_closed_s₃₄ {s : List (Fin 2)} (hs : s = s₃ ∨ s = s₄) {h r : ℕ} (hh : 4 ≤ h)
    (hr : r < 6) : D s (6 * h + r) = 2 * h + [0, 0, 0, 1, 1, 1].getD r 0 := by
  rcases hs with rfl | rfl
  · refine D_closed_of_base (by decide) _ (fun r hr => ?_) hh hr
    rw [D_eq_getD table2_s₃ (by omega)]
    interval_cases r <;> rfl
  · refine D_closed_of_base (by decide) _ (fun r hr => ?_) hh hr
    rw [D_eq_getD table2_s₄ (by omega)]
    interval_cases r <;> rfl

/-- The values below index `24` are at most `8` in all four rows. -/
theorem D_le_eight {s : List (Fin 2)} (hs : s ∈ blocks) {j : ℕ} (hj : j < 24) : D s j ≤ 8 := by
  obtain ⟨-, -, h, -⟩ := table2_facts hs
  exact h j hj

theorem D_le_D_succ {s : List (Fin 2)} (hs : s ∈ blocks) :
    ∀ k, 24 ≤ k → D s k ≤ D s (k + 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk
  obtain ⟨-, hbase, -, -⟩ := table2_facts hs
  rcases le_or_gt k 29 with hk' | hk'
  · exact hbase k hk hk'
  have h1 := D_add_six hs (k - 6) (by omega)
  have h2 := D_add_six hs (k - 5) (by omega)
  have h3 := ih (k - 6) (by omega) (by omega)
  rw [show k - 6 + 6 = k by omega] at h1
  rw [show k - 5 + 6 = k + 1 by omega, show k - 5 = k - 6 + 1 by omega] at h2
  omega

/-- From index `24` on, `D_s` is nondecreasing. -/
theorem D_mono {s : List (Fin 2)} (hs : s ∈ blocks) {k j : ℕ} (hk : 24 ≤ k) (hkj : k ≤ j) :
    D s k ≤ D s j := by
  induction j, hkj using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih => exact ih.trans (D_le_D_succ hs j (by omega))

/-- **Eq. (3)**: `P(s^ω[0:j]) = D_s(j)` for `j ≥ 24`. -/
theorem P_pre_eq_D {s : List (Fin 2)} (hs : s ∈ blocks) {j : ℕ} (hj : 24 ≤ j) :
    P (pre (cyc s) j) = D s j := by
  refine le_antisymm (P_le_iff.mpr fun k hk => ?_) ?_
  · rw [length_pre] at hk
    rw [take_pre _ hk]
    rcases lt_or_ge k 24 with hk24 | hk24
    · obtain ⟨-, -, -, h24⟩ := table2_facts hs
      have := D_mono hs le_rfl hj
      rw [h24] at this
      exact (D_le_eight hs hk24).trans this
    · exact D_mono hs hk24 hk
  · exact PL_le_P _

end Papers.arxiv_2612_34732
