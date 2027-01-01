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

public import Papers.arxiv_2612_34732.Saarela

/-!
# The sharper upper bound (Section 2: Theorem 1 and the bound of Corollary 2)

`main_bound` is Theorem 1: for a factor `w[i:j]` (`0 ≤ i < j ≤ |w|`),
`PL(w[i:j]) ≤ PL(w[0:j]) + max{0, P⁻(w[0:j]) - 1} ≤ P(w) + PL(w[0:j]) - 1 ≤ 2P(w) - 1`.
In `ℕ`, `max{0, b - 1}` is the truncated difference `b - 1`; the other two differences are
exact because `PL(w[0:j]) ≥ 1` and `P(w) ≥ 1`.

The proof follows the paper: fix an optimal factorization `w[0:j] = p₁ ⋯ p_m`, locate the
block `p_{r+1}` containing position `i`, and, if `i` is not a boundary, reflect the suffix of
`p_{r+1}` starting at `i` to a factor ending at a proper prefix `w[0:i']`, then apply
Lemma 1. The induction over the blocks is `PL_drop_le_of_factorization`.
-/

public section

namespace Papers.arxiv_2612_34732

variable {α : Type*}

/-- Reflection inside a palindrome: the suffix `p[t:]` of a palindrome `p` is the reversal of
its prefix of length `|p| - t`, so Lemma 1 bounds `PL(p[t:])` by
`PL(X) + PL(X · p[0:|p|-t])` for any word `X`. -/
theorem PL_drop_palindrome_le (X : List α) {p : List α} (hp : p.Palindrome) {t : ℕ}
    (ht : t ≤ p.length) : PL (p.drop t) ≤ PL X + PL (X ++ p.take (p.length - t)) := by
  have h1 : (p.drop t).reverse = p.take (p.length - t) := by
    have h := List.take_reverse (xs := p) (i := p.length - t)
    rw [hp.reverse_eq, Nat.sub_sub_self ht] at h
    exact h.symm
  rw [← PL_reverse (p.drop t), h1]
  exact saarela X _

/-- Case 1 of the proof of Theorem 1: `i` is the left end of the block `p_{r+1}`. -/
theorem PL_drop_le_of_factorization_boundary (b : ℕ) {ps : List (List α)} {X : List α}
    (hps : ∀ p ∈ ps, p ≠ [] ∧ p.Palindrome) :
    PL ((X ++ ps.flatten).drop X.length) ≤ PL X + ps.length + (b - 1) := by
  rw [List.drop_left]
  have := PL_flatten_le fun p hp => (hps p hp).right
  omega

/-- Case 2 of the proof of Theorem 1: `i` lies strictly inside the block `p_{r+1} = p`. -/
theorem PL_drop_le_of_factorization_inside (b : ℕ) {p : List α} {rest : List (List α)}
    {X : List α} {i : ℕ} (hp : p.Palindrome) (hrest : ∀ r ∈ rest, r.Palindrome)
    (hi1 : X.length < i) (hi2 : i < X.length + p.length)
    (hb : PL ((X ++ (p ++ rest.flatten)).take (X.length + (p.length - (i - X.length)))) ≤ b) :
    PL ((X ++ (p ++ rest.flatten)).drop i) ≤ PL X + (rest.length + 1) + (b - 1) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hi1
  have ht : X.length + t + 1 - X.length = t + 1 := by omega
  rw [ht, List.take_length_add_append, List.take_append_of_le_length (by omega)] at hb
  rw [Nat.add_assoc, List.drop_length_add_append, List.drop_append_of_le_length (by omega)]
  have h1 := PL_drop_palindrome_le X hp (t := t + 1) (by omega)
  have h2 := PL_append_le (p.drop (t + 1)) rest.flatten
  have h3 := PL_flatten_le hrest
  omega

/-- The induction over the blocks of a palindromic factorization in the proof of Theorem 1:
if `V = X p₁ ⋯ p_m` and every proper prefix of `V` longer than `X` has palindromic length at
most `b`, then `PL(V[i:]) ≤ PL(X) + m + max{0, b - 1}` for `|X| ≤ i < |V|`. -/
theorem PL_drop_le_of_factorization (b : ℕ) :
    ∀ (ps : List (List α)) (X : List α) (i : ℕ), (∀ p ∈ ps, p ≠ [] ∧ p.Palindrome) →
      X.length ≤ i → i < X.length + ps.flatten.length →
      (∀ k, X.length < k → k < X.length + ps.flatten.length →
        PL ((X ++ ps.flatten).take k) ≤ b) →
      PL ((X ++ ps.flatten).drop i) ≤ PL X + ps.length + (b - 1)
  | [], X, i, _, h1, h2, _ => by
    rw [List.flatten_nil, List.length_nil] at h2
    omega
  | p :: rest, X, i, hps, h1, h2, hb => by
    obtain ⟨hpne, hp⟩ := hps p List.mem_cons_self
    have hrest : ∀ r ∈ rest, r ≠ [] ∧ r.Palindrome := fun r hr => hps r (List.mem_cons_of_mem p hr)
    have hp0 := List.length_pos_iff.mpr hpne
    rw [List.flatten_cons, List.length_append] at h2 hb
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact PL_drop_le_of_factorization_boundary b hps
    rw [List.flatten_cons, List.length_cons]
    rcases lt_or_ge i (X.length + p.length) with hin | hout
    · exact PL_drop_le_of_factorization_inside b hp (fun r hr => (hrest r hr).right) hlt hin
        (hb _ (by omega) (by omega))
    · have ih := PL_drop_le_of_factorization b rest (X ++ p) i hrest
        (by rw [List.length_append]; omega) (by rw [List.length_append]; omega)
        (fun k hk1 hk2 => by
          rw [List.append_assoc]
          exact hb k (by rw [List.length_append] at hk1; omega)
            (by rw [List.length_append] at hk2; omega))
      have hX := PL_append_le X p
      have hp1 := PL_le_one_of_palindrome hp
      rw [List.append_assoc] at ih
      omega

/-- The first inequality of Theorem 1, for the prefix `v = w[0:j]` itself:
`PL(v[i:]) ≤ PL(v) + max{0, P⁻(v) - 1}` for `i < |v|`. -/
theorem PL_drop_le (v : List α) {i : ℕ} (hi : i < v.length) :
    PL (v.drop i) ≤ PL v + (Pminus v - 1) := by
  obtain ⟨ps, ⟨hflat, hps⟩, hlen⟩ := exists_isPalFactorization_length_eq_PL v
  have h := PL_drop_le_of_factorization (Pminus v) ps [] i hps (Nat.zero_le i)
    (by rw [List.length_nil, Nat.zero_add, hflat]; exact hi) (fun k _ hk => by
      rw [List.nil_append, hflat]
      rw [List.length_nil, Nat.zero_add, hflat] at hk
      exact PL_take_le_Pminus v hk)
  rw [List.nil_append, hflat, PL_nil, hlen, Nat.zero_add] at h
  exact h

/-- **Theorem 1.** Let `w` be a finite word and `0 ≤ i < j ≤ |w|` (so `w ≠ ε` and
`P(w) = n ≥ 1`). Then
`PL(w[i:j]) ≤ PL(w[0:j]) + max{0, P⁻(w[0:j]) - 1} ≤ P(w) + PL(w[0:j]) - 1 ≤ 2P(w) - 1`. -/
theorem main_bound (w : List α) {i j : ℕ} (hij : i < j) (hj : j ≤ w.length) :
    PL (slice w i j) ≤ PL (w.take j) + (Pminus (w.take j) - 1) ∧
      PL (w.take j) + (Pminus (w.take j) - 1) ≤ P w + PL (w.take j) - 1 ∧
      P w + PL (w.take j) - 1 ≤ 2 * P w - 1 := by
  have hlen : (w.take j).length = j := List.length_take_of_le hj
  have hne : w.take j ≠ [] := List.ne_nil_of_length_pos (by omega)
  have h1 := PL_pos hne
  have h2 := PL_take_le_P w hj
  have h3 : Pminus (w.take j) ≤ P w := (Pminus_le_P _).trans (P_take_le w j)
  refine ⟨PL_drop_le _ (by omega), by omega, by omega⟩

/-- **Corollary 2** (finite words): `F(w) ≤ 2P(w) - 1` for every finite word (the paper
assumes `w` nonempty; for `w = ε` both sides are `0`). -/
theorem F_le_two_mul_P_sub_one (w : List α) : F w ≤ 2 * P w - 1 := by
  refine F_le_iff.mpr fun i _ j hj => ?_
  rcases lt_or_ge i j with hij | hij
  · obtain ⟨h1, h2, h3⟩ := main_bound w hij hj
    exact h1.trans (h2.trans h3)
  · rw [slice_eq_nil_of_le w hij, PL_nil]
    exact Nat.zero_le _

@[simp] theorem F_nil : F ([] : List α) = 0 :=
  Nat.eq_zero_of_le_zero (F_le_iff.mpr fun i _ j _ => by
    rw [slice, List.take_nil, List.drop_nil, PL_nil])

theorem PL_fac_le_of_P_pre_le (u : ℕ → α) {n : ℕ} (hn : ∀ j, P (pre u j) ≤ n) (i j : ℕ) :
    PL (fac u i j) ≤ 2 * n - 1 := by
  rcases lt_or_ge i j with hij | hij
  · have h := PL_slice_le_F (pre u j) (i := i) (j := j) (by rw [length_pre]; omega)
      (by rw [length_pre])
    rw [slice_pre] at h
    have := F_le_two_mul_P_sub_one (pre u j)
    have := hn j
    omega
  · rw [List.eq_nil_of_length_eq_zero (l := fac u i j) (by rw [length_fac]; omega), PL_nil]
    exact Nat.zero_le _

/-- **Corollary 2** (right-infinite words): if `P(u) = n` is finite, then `F(u) ≤ 2n - 1`.
Every factor `u[i:j]` lies in the prefix `u[0:j]`, whose prefix bound is at most `n`. -/
theorem Finf_le_two_mul_sub_one {u : ℕ → α} {n : ℕ} (hn : Pinf u = n) :
    Finf u ≤ ((2 * n - 1 : ℕ) : ℕ∞) := by
  refine iSup₂_le fun i j =>
    ENat.natCast_le_natCast.mpr (PL_fac_le_of_P_pre_le u (fun j => ?_) i j)
  have := P_pre_le_Pinf u j
  rw [hn] at this
  exact ENat.natCast_le_natCast.mp this

/-- The upper bound in Corollary 2: `M_q(n) ≤ 2n - 1` for every alphabet size `q`. -/
theorem Mq_le (q n : ℕ) : Mq q n ≤ ((2 * n - 1 : ℕ) : ℕ∞) := by
  refine sSup_le fun x hx => ?_
  rcases hx with ⟨w, hw, rfl⟩ | ⟨u, hu, rfl⟩
  · have := F_le_two_mul_P_sub_one w
    exact ENat.natCast_le_natCast.mpr (by omega)
  · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top n) hu)
    rw [← hm, ENat.natCast_le_natCast] at hu
    exact (Finf_le_two_mul_sub_one hm.symm).trans (ENat.natCast_le_natCast.mpr (by omega))

theorem M_le (n : ℕ) : M n ≤ ((2 * n - 1 : ℕ) : ℕ∞) :=
  iSup₂_le fun q _ => Mq_le q n

end Papers.arxiv_2612_34732
