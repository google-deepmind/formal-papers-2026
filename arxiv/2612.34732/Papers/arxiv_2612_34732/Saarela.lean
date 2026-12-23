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

public import Papers.arxiv_2612_34732.Basic

/-!
# Saarela's inequality (Lemma 1)

The paper quotes Lemma 1 (`PL(b) ≤ PL(a) + PL(ab)`) from Saarela without proof; we prove it.
The core step is `PL_le_one_add_PL_palindrome_append`: deleting a palindromic prefix `q`
increases the palindromic length by at most one. It rests on the combinatorial fact
`exists_palindrome_append_of_palindrome_append`: if `q` and `qc` are palindromes, then `c`
is a product of two (possibly empty) palindromes.
-/

public section

namespace Papers.arxiv_2612_34732

variable {α : Type*}

theorem reverse_append_eq_of_palindrome {q c : List α} (hq : q.Palindrome)
    (hqc : (q ++ c).Palindrome) : c.reverse ++ q = q ++ c := by
  have h := hqc.reverse_eq
  rwa [List.reverse_append, hq.reverse_eq] at h

/-- If `q` and `qc` are palindromes, then `c = z₁ z₂` for palindromes `z₁, z₂`. -/
theorem exists_palindrome_append_of_palindrome_append {q c : List α} (hq : q.Palindrome)
    (hqc : (q ++ c).Palindrome) :
    ∃ z₁ z₂ : List α, z₁.Palindrome ∧ z₂.Palindrome ∧ c = z₁ ++ z₂ := by
  induction hn : q.length using Nat.strong_induction_on generalizing q c with
  | _ n ih =>
  rcases List.append_eq_append_iff.mp (reverse_append_eq_of_palindrome hq hqc) with
    ⟨as, hq1, hq2⟩ | ⟨bs, hc1, hc2⟩
  · have has : as.Palindrome := by
      refine List.Palindrome.of_reverse_eq (List.append_cancel_left (as := c.reverse) ?_)
      rw [← hq1, ← List.reverse_append, ← hq2, hq.reverse_eq]
    rcases eq_or_ne c [] with rfl | hc
    · exact ⟨[], [], List.Palindrome.nil, List.Palindrome.nil, rfl⟩
    · have hlt : as.length < n := by
        rw [← hn, hq2, List.length_append]
        have := List.length_pos_iff.mpr hc
        omega
      exact ih _ hlt has (hq2 ▸ hq) rfl
  · refine ⟨bs, q, List.Palindrome.of_reverse_eq (List.append_cancel_left (as := q) ?_), hq, hc2⟩
    rw [← hc1, hc2, List.reverse_append, hq.reverse_eq]

/-- The long case of `PL_le_one_add_PL_palindrome_append`: the first block `p` of an optimal
factorization of `qy` extends `q`. -/
theorem PL_le_of_first_block_long {q p c R y : List α} (hq : q.Palindrome)
    (hp : p.Palindrome) (hpq : p = q ++ c) (hy : y = c ++ R) :
    PL y ≤ 2 + PL R := by
  obtain ⟨z₁, z₂, hz₁, hz₂, rfl⟩ :=
    exists_palindrome_append_of_palindrome_append hq (hpq ▸ hp)
  have h1 := PL_le_one_of_palindrome hz₁
  have h2 := PL_le_one_of_palindrome hz₂
  have h3 := PL_append_le (z₁ ++ z₂) R
  have h4 := PL_append_le z₁ z₂
  rw [hy]
  omega

/-- Deleting a palindromic prefix increases the palindromic length by at most one. -/
theorem PL_le_one_add_PL_palindrome_append {q : List α} (hq : q.Palindrome) (y : List α) :
    PL y ≤ 1 + PL (q ++ y) := by
  induction hn : q.length using Nat.strong_induction_on generalizing q y with
  | _ n ih =>
  obtain ⟨ps, ⟨hflat, hmem⟩, hlen⟩ := exists_isPalFactorization_length_eq_PL (q ++ y)
  rcases ps with _ | ⟨p, rest⟩
  · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp (hflat.symm.trans List.flatten_nil)
    simp
  obtain ⟨hpne, hp⟩ := hmem p List.mem_cons_self
  have hR : PL rest.flatten ≤ rest.length :=
    PL_le_length_of ⟨rfl, fun r hr => hmem r (List.mem_cons_of_mem p hr)⟩
  rw [List.length_cons] at hlen
  rw [List.flatten_cons] at hflat
  rcases List.append_eq_append_iff.mp hflat with ⟨as, hq1, hR1⟩ | ⟨bs, hp1, hy1⟩
  · obtain ⟨z₁, z₂, hz₁, hz₂, rfl⟩ :=
      exists_palindrome_append_of_palindrome_append hp (hq1 ▸ hq)
    have hlen' : z₁.length + z₂.length + p.length = n := by
      rw [← hn, hq1]
      simp only [List.length_append]
      omega
    have hp0 := List.length_pos_iff.mpr hpne
    have h1 := ih z₁.length (by omega) hz₁ (z₂ ++ y) rfl
    have h2 := ih z₂.length (by omega) hz₂ y rfl
    rw [hR1, List.append_assoc] at hR
    omega
  · have := PL_le_of_first_block_long hq hp hp1 hy1
    omega

/-- **Lemma 1** (Saarela, Lemma 6): `PL(b) ≤ PL(a) + PL(ab)` for all finite words `a, b`. -/
theorem saarela (a b : List α) : PL b ≤ PL a + PL (a ++ b) := by
  obtain ⟨ps, ⟨rfl, hmem⟩, hlen⟩ := exists_isPalFactorization_length_eq_PL a
  rw [← hlen]
  clear hlen
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have h1 := ih fun r hr => hmem r (List.mem_cons_of_mem p hr)
    obtain ⟨-, hp⟩ := hmem p List.mem_cons_self
    have h2 := PL_le_one_add_PL_palindrome_append hp (ps.flatten ++ b)
    rw [List.flatten_cons, List.append_assoc, List.length_cons]
    omega

end Papers.arxiv_2612_34732
