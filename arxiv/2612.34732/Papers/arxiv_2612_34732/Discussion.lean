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

public import Papers.arxiv_2612_34732.Binary

/-!
# Remarks of Sections 1, 4 and 5

* `Mq_eq_sSup_finite` (Section 1): allowing infinite words does not change `M_q(n)`;
* `F_le_two_mul_P` (Section 1): Saarela's bound `F(w) ≤ 2P(w)`, derived from Lemma 1;
* `example11_bound` (Section 1): the quoted bound `M_2(n + 3) ≥ 2n - 1`, from Theorem 3;
* `unary_of_P_le_one` (Section 1): if `P(w) ≤ 1`, every prefix is a palindrome and `w` is
  unary;
* `section4_example` (Section 4): the word `abcbad` attains equality in Lemma 1 with `2n = 4`
  for the endpoint prefixes, while its intermediate prefix `abc` has palindromic length `3`;
* `PL_take_eq_of_extremal`, `extremal_cut` (Section 5): the equality case of Theorem 1;
* `Mq_one`, `two_letters` (Section 5): `M_1(n) = 1`, so two letters are necessary and
  sufficient for `n ≥ 2`. (The length `9n - 7` of the binary construction is `length_bigW`.)
-/

public section

namespace Papers.arxiv_2612_34732

variable {α : Type*}

/-! ### Section 1 -/

theorem fac_infix_pre (u : ℕ → α) (i j : ℕ) : fac u i j <:+: pre u j := by
  rcases le_or_gt i j with h | h
  · rw [pre_eq_append_fac u h]
    exact (List.suffix_append _ _).isInfix
  · rw [List.eq_nil_of_length_eq_zero (by rw [length_fac]; omega : (fac u i j).length = 0)]
    exact List.nil_infix

/-- Allowing both finite and infinite words gives the same extremal value as allowing finite
words alone: `M_q(n)` is the supremum of `F(w)` over finite words `w` with `P(w) ≤ n`. -/
theorem Mq_eq_sSup_finite (q n : ℕ) :
    Mq q n = sSup {x | ∃ w : List (Fin q), P w ≤ n ∧ x = (F w : ℕ∞)} := by
  refine le_antisymm (sSup_le fun x hx => ?_) (sSup_le_sSup Set.subset_union_left)
  rcases hx with hx | ⟨u, hu, rfl⟩
  · exact le_sSup hx
  · refine iSup₂_le fun i j => le_sSup_of_le ⟨pre u j, ?_, rfl⟩
      (ENat.natCast_le_natCast.mpr (PL_le_F_of_isInfix (fac_infix_pre u i j)))
    exact ENat.natCast_le_natCast.mp ((P_pre_le_Pinf u j).trans hu)

/-- Saarela's bound `F(w) ≤ 2P(w)`, which Lemma 1 yields immediately:
`PL(w[i:j]) ≤ PL(w[0:i]) + PL(w[0:j])`. -/
theorem F_le_two_mul_P (w : List α) : F w ≤ 2 * P w := by
  refine F_le_iff.mpr fun i hi j hj => ?_
  rcases le_or_gt i j with hij | hij
  · have h := saarela (w.take i) (slice w i j)
    have h2 : (w.take j).take i = w.take i := by rw [List.take_take, Nat.min_eq_left hij]
    have h3 := List.take_append_drop i (w.take j)
    rw [h2] at h3
    rw [slice, h3] at h
    have := PL_take_le_P w hi
    have := PL_take_le_P w hj
    rw [slice]
    omega
  · rw [slice_eq_nil_of_le w hij.le, PL_nil]
    exact Nat.zero_le _

theorem palindrome_of_PL_le_one {w : List α} (h : PL w ≤ 1) : w.Palindrome := by
  obtain ⟨ps, ⟨hflat, hmem⟩, hlen⟩ := exists_isPalFactorization_length_eq_PL w
  rcases ps with _ | ⟨p, _ | ⟨q, ps⟩⟩
  · rw [← hflat]
    exact List.Palindrome.nil
  · obtain ⟨-, hp⟩ := hmem p List.mem_cons_self
    rw [← hflat, List.flatten_singleton]
    exact hp
  · rw [List.length_cons, List.length_cons] at hlen
    omega

/-- If `P(w) ≤ 1`, every prefix of `w` is a palindrome, which forces `w` to be unary. -/
theorem unary_of_P_le_one {w : List α} (h : P w ≤ 1) :
    (∀ j ≤ w.length, (w.take j).Palindrome) ∧
      ∀ k (hk : k < w.length), w[k] = w[0]'(by omega) := by
  have hpal : ∀ j ≤ w.length, (w.take j).Palindrome := fun j hj =>
    palindrome_of_PL_le_one ((PL_take_le_P w hj).trans h)
  refine ⟨hpal, fun k hk => ?_⟩
  have hk' : k + 1 ≤ w.length := hk
  have h1 := palindrome_iff_getElem.mp (hpal (k + 1) hk') 0 (by rw [List.length_take]; omega)
  simpa only [List.getElem_take, List.length_take, Nat.min_eq_left hk', Nat.add_sub_cancel,
    Nat.sub_zero] using h1

/-! ### Section 4 -/

/-- The bound that Section 1 quotes from Saarela's binary Example 11, `M_2(n + 3) ≥ 2n - 1` for
`n ≥ 2`. Saarela's example word is not formalized; the bound follows from Theorem 3. -/
theorem example11_bound {n : ℕ} (hn : 2 ≤ n) : ((2 * n - 1 : ℕ) : ℕ∞) ≤ Mq 2 (n + 3) := by
  rw [theorem3_Mq le_rfl (by omega)]
  exact ENat.natCast_le_natCast.mpr (by omega)

/-- The example of Section 4 (`n = 2`, `w = abcbad`, `x = ab`, `y = cbad`):
`PL(ab) = 2`, `PL(abcbad) = PL((abcba)(d)) = 2` and `PL(cbad) = 4`, so the endpoint bound
`PL(y) ≤ PL(x) + PL(xy) = 2n` of Lemma 1 is attained; the intermediate prefix
`w[0:3] = abc` (with `i = 2` reflected inside `p₁ = abcba` to `i' = 0 + 5 - 2 = 3`) has
palindromic length `3 > 2`, so `P(w) > 2`. -/
theorem section4_example :
    PL ['a', 'b'] = 2 ∧ PL ['a', 'b', 'c', 'b', 'a', 'd'] = 2 ∧
      IsPalFactorization ['a', 'b', 'c', 'b', 'a', 'd'] [['a', 'b', 'c', 'b', 'a'], ['d']] ∧
      PL ['c', 'b', 'a', 'd'] = 4 ∧
      PL ['c', 'b', 'a', 'd'] = PL ['a', 'b'] + PL (['a', 'b'] ++ ['c', 'b', 'a', 'd']) ∧
      PL (['a', 'b', 'c', 'b', 'a', 'd'].take 3) = 3 ∧ 2 < P ['a', 'b', 'c', 'b', 'a', 'd'] := by
  have h1 : PL ['a', 'b'] = 2 := PL_eq_of_table' (by decide +kernel)
  have h2 : PL ['a', 'b', 'c', 'b', 'a', 'd'] = 2 := PL_eq_of_table' (by decide +kernel)
  have h3 : PL ['c', 'b', 'a', 'd'] = 4 := PL_eq_of_table' (by decide +kernel)
  have h4 : PL (['a', 'b', 'c', 'b', 'a', 'd'].take 3) = 3 :=
    PL_eq_of_table' (by decide +kernel)
  have h5 := PL_take_le_P ['a', 'b', 'c', 'b', 'a', 'd'] (j := 3) (by decide)
  refine ⟨h1, h2, by decide, h3, ?_, h4, by omega⟩
  rw [List.cons_append, List.cons_append, List.nil_append, h1, h2, h3]

/-! ### Section 5 -/

theorem take_take_of_le {l : List α} {k j : ℕ} (h : k ≤ j) : (l.take j).take k = l.take k := by
  rw [List.take_take, Nat.min_eq_left h]

/-- If `P(w) = n` and `PL(w[i:j]) = 2n - 1`, then `PL(w[0:j]) = n` (by Theorem 1). -/
theorem PL_take_eq_of_extremal {w : List α} {n i j : ℕ} (hP : P w = n) (hij : i < j)
    (hj : j ≤ w.length) (hPL : PL (slice w i j) = 2 * n - 1) : PL (w.take j) = n := by
  obtain ⟨h1, h2, -⟩ := main_bound w hij hj
  have h3 := PL_take_le_P w hj
  have h4 := PL_pos (w := w.take j) (List.ne_nil_of_length_pos (by rw [List.length_take]; omega))
  omega

/-- If `w[0:j] = X p R`, then `X · p[0:|p|-t] = w[0:i']` with `i' = 2|X| + |p| - (|X| + t)`:
the prefix obtained by reflecting the cut `|X| + t` inside the block `p`. -/
theorem take_reflect {w X p R : List α} {j t : ℕ} (hw : w.take j = X ++ (p ++ R))
    (ht : t ≤ p.length) :
    X ++ p.take (p.length - t) = w.take (2 * X.length + p.length - (X.length + t)) := by
  have hpj : X.length + (p.length - t) ≤ j := by
    have hlen := congrArg List.length hw
    rw [List.length_take, List.length_append, List.length_append] at hlen
    omega
  rw [show 2 * X.length + p.length - (X.length + t) = X.length + (p.length - t) by omega,
    ← take_take_of_le hpj, hw, List.take_length_add_append,
    List.take_append_of_le_length (by omega)]

/-- The equality case of Theorem 1 (Section 5). Let `P(w) = n ≥ 2` and `PL(w[i:j]) = 2n - 1`,
and let `w[0:j] = X p R` come from an optimal palindromic factorization `qs ++ p :: rs` of
`w[0:j]` (`X = qs.flatten`, `R = rs.flatten`) whose block `p = w[v_r : v_{r+1}]` contains the
cut, `v_r ≤ i < v_{r+1}`. Then the cut lies strictly inside the block (`v_r < i`), and the
reflected prefix `w[0:i']`, `i' = v_r + v_{r+1} - i`, also has palindromic length `n`. -/
theorem extremal_cut {w : List α} {n i j : ℕ} (hn : 2 ≤ n) (hP : P w = n) (hij : i < j)
    (hj : j ≤ w.length) (hPL : PL (slice w i j) = 2 * n - 1) {qs rs : List (List α)}
    {p : List α} (hfac : IsPalFactorization (w.take j) (qs ++ p :: rs))
    (hopt : (qs ++ p :: rs).length = PL (w.take j)) (hi1 : qs.flatten.length ≤ i)
    (hi2 : i < qs.flatten.length + p.length) :
    qs.flatten.length < i ∧ PL (w.take (2 * qs.flatten.length + p.length - i)) = n := by
  have hPLj := PL_take_eq_of_extremal hP hij hj hPL
  obtain ⟨hflat, hmem⟩ := hfac
  obtain ⟨-, hp⟩ := hmem p (List.mem_append_right _ List.mem_cons_self)
  have hrs : PL rs.flatten ≤ rs.length := PL_flatten_le fun r hr => by
    obtain ⟨-, h⟩ := hmem r (List.mem_append_right _ (List.mem_cons_of_mem _ hr))
    exact h
  have hqs : PL qs.flatten ≤ qs.length := PL_flatten_le fun q hq => by
    obtain ⟨-, h⟩ := hmem q (List.mem_append_left _ hq)
    exact h
  rw [List.length_append, List.length_cons] at hopt
  have hw : w.take j = qs.flatten ++ (p ++ rs.flatten) := by
    rw [← hflat, List.flatten_append, List.flatten_cons]
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi1
  rw [slice, hw, List.drop_length_add_append, List.drop_append_of_le_length (by omega)] at hPL
  have hsl := PL_append_le (p.drop t) rs.flatten
  have ht : 0 < t := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · rw [List.drop_zero] at hsl hPL
      have := PL_le_one_of_palindrome hp
      omega
    · exact ht
  refine ⟨by omega, ?_⟩
  have hrefl := PL_drop_palindrome_le qs.flatten hp (t := t) (by omega)
  rw [take_reflect hw (by omega)] at hrefl
  have := PL_le_P_of_isPrefix
    (List.take_prefix (2 * qs.flatten.length + p.length - (qs.flatten.length + t)) w)
  omega

theorem palindrome_of_subsingleton [Subsingleton α] (l : List α) : l.Palindrome :=
  List.Palindrome.of_reverse_eq
    (List.ext_getElem List.length_reverse fun _ _ _ => Subsingleton.elim _ _)

/-- On a unary alphabet every nonempty word is a palindrome, so `M_1(n) = 1` for `n ≥ 1`. -/
theorem Mq_one {n : ℕ} (hn : 1 ≤ n) : Mq 1 n = ((1 : ℕ) : ℕ∞) := by
  have hPL : ∀ v : List (Fin 1), PL v ≤ 1 := fun v =>
    PL_le_one_of_palindrome (palindrome_of_subsingleton v)
  have hF : ∀ v : List (Fin 1), F v ≤ 1 := fun v =>
    F_le_iff.mpr fun _ _ _ _ => hPL _
  refine le_antisymm (sSup_le fun x hx => ?_) ?_
  · rcases hx with ⟨w, -, rfl⟩ | ⟨u, -, rfl⟩
    · exact ENat.natCast_le_natCast.mpr (hF w)
    · exact iSup₂_le fun i j => ENat.natCast_le_natCast.mpr (hPL _)
  · have h0 : PL ([0] : List (Fin 1)) = 1 :=
      le_antisymm (hPL _) (PL_pos (List.cons_ne_nil _ _))
    refine le_sSup (Set.mem_union_left _ ⟨[0], ?_, ?_⟩)
    · exact (P_le_iff.mpr fun _ _ => hPL _).trans hn
    · have h1 : PL ([0] : List (Fin 1)) ≤ F ([0] : List (Fin 1)) :=
        PL_le_F_of_isInfix (List.infix_refl _)
      rw [le_antisymm (hF _) (h0.symm.le.trans h1)]

/-- For `n ≥ 2`, two letters are necessary and sufficient for exact sharpness:
`M_1(n) < 2n - 1 = M_2(n)`. -/
theorem two_letters {n : ℕ} (hn : 2 ≤ n) :
    Mq 1 n < ((2 * n - 1 : ℕ) : ℕ∞) ∧ Mq 2 n = ((2 * n - 1 : ℕ) : ℕ∞) := by
  refine ⟨?_, theorem3_Mq le_rfl (by omega)⟩
  rw [Mq_one (by omega)]
  exact ENat.natCast_lt_natCast.mpr (by omega)

end Papers.arxiv_2612_34732
