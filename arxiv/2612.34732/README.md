# Formalization of `arxiv:2612.34732`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Georgii Khaziev, *A Sharp Bound on the Palindromic Length of Factors
and Binary Extremal Words*, `arXiv:2612.34732v1`. For a word `w`, `P(w)` and `F(w)` are the
maxima of the palindromic lengths of the prefixes and of the factors of `w`. Saarela proved
`F(w) ≤ 2P(w)`; the paper improves this to `F(w) ≤ 2P(w) - 1` (Theorem 1, Corollary 2) and
shows that the bound is attained by binary words for every `n = P(w) ≥ 1` (Theorem 3), so
`M(n) = M_q(n) = 2n - 1` for `q ≥ 2`. Every numbered result of the paper is formalized,
including Saarela's inequality (Lemma 1), which the paper quotes without proof and which is
proved here. The finite tables of the paper (Tables 1 and 2) are checked by a verified
implementation of the recurrence (1) evaluated with `decide +kernel`.

## Source & Attribution

- **Title**: *A Sharp Bound on the Palindromic Length of Factors and Binary Extremal Words*
- **Author(s)**: Georgii Khaziev
- **Copyright**: Copyright © 2026 Georgii Khaziev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2612.34732 (`arXiv:2612.34732v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Lean 4 formalization license:** Apache-2.0.

## Main Results

| Source Result | Lean Declaration |
| :--- | :--- |
| Lemma 1 (Saarela) | `Papers.arxiv_2612_34732.saarela` |
| Theorem 1 | `Papers.arxiv_2612_34732.main_bound` |
| Corollary 2 | `Papers.arxiv_2612_34732.corollary2` |
| Theorem 3 | `Papers.arxiv_2612_34732.theorem3`, `Papers.arxiv_2612_34732.theorem3_Mq` |
| Lemma 2 | `Papers.arxiv_2612_34732.embedding` |
| Eq. (1) | `Papers.arxiv_2612_34732.PL_pre_eq_one_add_min`, `Papers.arxiv_2612_34732.PL_eq_one_add_min` |
| Eq. (2) | `Papers.arxiv_2612_34732.D_closed_s₁₂`, `Papers.arxiv_2612_34732.D_closed_s₃₄` |
| Eq. (3) | `Papers.arxiv_2612_34732.P_pre_eq_D` |

## Section Map

| Module | Content |
| :--- | :--- |
| `Papers/arxiv_2612_34732/Defs.lean` | Section 1 definitions: palindromic factorizations, `PL`, factors `w[i:j]`, `P`, `F`, `P⁻`, prefixes and factors of infinite words, `P` and `F` of infinite words, `M_q(n)`, `M(n)` |
| `Papers/arxiv_2612_34732/Basic.lean` | Elementary properties: optimal factorizations exist, subadditivity, invariance under reversal and injective relabelling, `P`/`F`/`P⁻` as maxima over prefixes/factors |
| `Papers/arxiv_2612_34732/Saarela.lean` | Lemma 1 (Saarela's inequality), proved |
| `Papers/arxiv_2612_34732/Main.lean` | Section 2: Theorem 1 and its proof (Cases 1 and 2, the reflection of the cut); the upper bounds of Corollary 2 |
| `Papers/arxiv_2612_34732/Recurrence.lean` | Eq. (1) for finite words and for prefixes of infinite words; the verified evaluator `table` |
| `Papers/arxiv_2612_34732/Period.lean` | Section 3.2: the blocks `s₁, …, s₄`, palindromes of `s^ω`, Table 2, the shift `D_s(j + 6) = D_s(j) + 2`, Eq. (2), Eq. (3) |
| `Papers/arxiv_2612_34732/Binary.lean` | Section 3: Lemma 2, the witnesses for `n = 1, 2`, Table 1 (`n = 3, 4`), the construction of Section 3.3 (`n ≥ 5`), Theorem 3, Corollary 2 |
| `Papers/arxiv_2612_34732/Discussion.lean` | Remarks of Section 1 (finite vs. infinite words, `F ≤ 2P`, `P ≤ 1`, the quoted Example 11 bound), the example of Section 4, the equality case and `M_1(n) = 1` of Section 5 |

## Paper-to-Lean Correspondence

All declarations are in namespace `Papers.arxiv_2612_34732`. Section numbers are those of the
compiled paper (Section 3.1 "An embedding lemma", Section 3.2 "Palindromic length in words of
period six", Section 3.3 "The construction for all `n ≥ 5`"); the unnumbered final section
"Formalization" describes the author's own Lean file and contains no mathematical claim.

| Paper item | Lean declaration | Faithful? / Notes |
| :--- | :--- | :--- |
| Section 1, words, reversal, palindromes | `List α`, `List.reverse`, `List.Palindrome` | Yes; the alphabet is any type `α` (the paper uses a finite alphabet `Σ`); right-infinite words are maps `ℕ → α`. |
| Section 1, `PL(w)` (minimum number of nonempty palindromes, `PL(ε) = 0`) | `IsPalFactorization`, `PL` | Yes; `PL` is the `sInf` of the lengths of palindromic factorizations, a nonempty set (`isPalFactorization_singletons`), and the minimum is attained (`exists_isPalFactorization_length_eq_PL`). |
| Section 1, `w[i:j]` | `slice` | Yes for `i ≤ j ≤ |w|` (the only case used). |
| Section 1, `P(w)`, `F(w)` (finite words) | `P`, `F` | Yes, as maxima over `w[0:j]` and `w[i:j]`; `PL_le_P_of_isPrefix`, `PL_le_F_of_isInfix` show every prefix/factor is covered. |
| Section 1, `P(w)`, `F(w)` (infinite words, suprema) | `Pinf`, `Finf` (with `pre`, `fac`) | Yes, valued in `ℕ∞`. |
| Section 1, `P⁻(v)` | `Pminus` | Yes for nonempty `v` (`P⁻(ε) = 0`; every use assumes `v ≠ ε`). |
| Section 1, `M_q(n)`, `M(n)` | `Mq`, `M` | Yes, with the `q`-letter alphabet `Fin q`; the paper's "maximum" is an `sSup` in `ℕ∞`, attained by Theorem 3 (`q ≥ 2`) and `Mq_one` (`q = 1`). |
| Section 1, finite and infinite words give the same extremal value | `Mq_eq_sSup_finite` | Yes (uses `fac_infix_pre`). |
| Lemma 1 (Saarela, Lemma 6) | `saarela` | Yes, for all finite words; proved here (the paper cites it). Key steps: `PL_le_one_add_PL_palindrome_append`, `exists_palindrome_append_of_palindrome_append`. |
| Section 1, Lemma 1 immediately yields `F(w) ≤ 2P(w)` | `F_le_two_mul_P` | Yes. |
| Section 1, Saarela's Example 9 (`(AA^RBB^R)^ω` over `2n - 2` letters) | — | Not formalized (cited; used in the paper only for the lower bound `M(n) ≥ 2n - 1`, which is obtained here from Theorem 3). |
| Section 1, `n = 1`: every nonempty prefix is a palindrome, so `w` is unary and `M(1) = 1` | `unary_of_P_le_one`, `palindrome_of_PL_le_one`, `corollary2` (`n = 1`) | Yes. |
| Section 1, `2n - 1 ≤ M(n) ≤ 2n` for `n ≥ 2` (previously known) | `F_le_two_mul_P`, `corollary2` | Implied (the sharper `M(n) = 2n - 1` is proved). |
| Section 1, Saarela's Example 11 gives `M_2(n + 3) ≥ 2n - 1` for `n ≥ 2` | `example11_bound` | The bound is proved (from Theorem 3); Saarela's example word itself is not formalized. |
| Section 1, results of Rukavicka and Frid–Puzynina–Zamboni | — | Not formalized (background, not used). |
| Theorem 1 | `main_bound` | Yes, with `n = P(w)`; the hypotheses `w ≠ ε` and `n ≥ 1` are dropped (they follow from `i < j ≤ |w|`). `max{0, b - 1}` is the truncated difference `b - 1` in `ℕ`; the other differences are exact since `PL(w[0:j]) ≥ 1` and `P(w) ≥ 1`. |
| Proof of Theorem 1, optimal factorization and the block containing `i` | `PL_drop_le_of_factorization`, `PL_drop_le` | Yes (induction over the blocks). |
| Proof of Theorem 1, Case 1 (`i = v_r`) | `PL_drop_le_of_factorization_boundary` | Yes. |
| Proof of Theorem 1, Case 2 (`v_r < i < v_{r+1}`), reflection of `u₂` (Figure 1) and Lemma 1 | `PL_drop_le_of_factorization_inside`, `PL_drop_palindrome_le` | Yes; Figure 1 is an illustration only. |
| Corollary 2, finite words | `corollary2`, `F_le_two_mul_P_sub_one` | Yes; `F_le_two_mul_P_sub_one` holds for every finite word (both sides are `0` for `ε`), `corollary2` states it for nonempty words as in the paper. |
| Corollary 2, infinite words with `P(w) = n < ∞` | `corollary2`, `Finf_le_two_mul_sub_one` | Yes (via `PL_fac_le_of_P_pre_le`). |
| Corollary 2, `M(n) = 2n - 1` for `n ≥ 1` | `corollary2`, `M_le`, `Mq_le` | Yes; the lower bound uses Theorem 3 instead of Saarela's Example 9 and `M(1) = 1` (see Notes). |
| Theorem 3 | `theorem3`, `theorem3_Mq` | Yes: a nonempty `W : List (Fin 2)` with `P(W) = n`, `F(W) = 2n - 1`, and `M_q(n) = 2n - 1` for `q ≥ 2`, `n ≥ 1`. |
| Lemma 2 | `embedding` (`embedding_P_le`) | Yes. |
| Section 3.1, `n = 1`: `W = 0` | `witness_one` | Yes. |
| Section 3.1, `n = 2`: `W = 0010011`, prefix values `0,1,1,2,2,1,2,2`, suffix `010011` of palindromic length `3` | `W₂`, `witness_two` | Yes. |
| Table 1 (`n = 3, 4`) | `A₃`, `B₃`, `A₄`, `B₄`, `table1_three`, `table1_four` | Yes: all table entries, and `P(W) = n`, `F(W) = 2n - 1` via Lemma 2. |
| Eq. (1) | `PL_pre_eq_one_add_min` (with `Lpre` for `L_s(j)`), `PL_eq_one_add_min` | Yes, for prefixes of any infinite word, and "the identical recurrence" for finite words. |
| Section 3.2, `D_s(j)`, the blocks `s₁, s₂, s₃, s₄` | `cyc`, `D`, `s₁`, `s₂`, `s₃`, `s₄`, `blocks` | Yes (`cyc s` is `s^ω`). |
| Section 3.2, no palindrome of length five or six in `s^ω` | `no_palindrome_five_six` | Yes, by checking the six phases. |
| Section 3.2, every palindrome has length at most four; `L_s(j) ⊆ {1, 2, 3, 4}`; `L_s(j + 6) = L_s(j)` for `j ≥ 4` | `length_le_four_of_palindrome`, `Lpre_subset`, `Lpre_add_six` | Yes. |
| Table 2 | `table2_s₁`, `table2_s₂`, `table2_s₃`, `table2_s₄` | Yes: all 136 entries (`0 ≤ j ≤ 33`), computed by the verified evaluator. |
| Section 3.2, `D_s(j + 6) = D_s(j) + 2` (for `24 ≤ j ≤ 27` from Table 2, then by induction) | `table2_facts`, `D_add_six` | Yes, for all `j ≥ 24`. |
| Eq. (2) with the offsets `c_s` | `D_closed_s₁₂`, `D_closed_s₃₄` | Yes, `h ≥ 4`, `0 ≤ r < 6`. |
| Section 3.2, offsets nondecreasing, values below index `24` at most `8` | `D_le_D_succ`, `D_mono`, `D_le_eight` | Yes. |
| Eq. (3) | `P_pre_eq_D` | Yes, for the four blocks and `j ≥ 24`. |
| Section 3.3, `T`, `A`, `B`, `W` | `bigA`, `bigB`, `bigW` (with `cyc s₁`) | Yes. |
| Section 3.3, `A^RB = T[0:6n-5]` and `PL(A^RB) = 2n - 1` | `bigA_reverse_append_bigB`, `PL_bigA_reverse_append_bigB` | Yes (`n ≥ 5`). |
| Section 3.3, phase relations (`101001`, `s₃`, `s₂`, `s₄`) | `s₁c`, `bigA_even`, `bigB_even`, `bigA_odd`, `bigB_odd` | Yes. |
| Section 3.3, complementing preserves palindromic length | `PL_map_of_injective` (and `P_map`, `Pminus_map`, `F_map`) | Yes, for any injective relabelling. |
| Section 3.3, `(P⁻(A), P(B))` by parity, then `P⁻(A) = P(B) = n - 1` (Table 2 for `5 ≤ n ≤ 8`, Eq. (2)–(3) for `n ≥ 9`) | `P_pre_closed`, `P_pre_even`, `P_pre_odd`, `Pminus_bigA_P_bigB` | Yes. |
| Section 3.3, `P(W) = n`, `F(W) = 2n - 1` by Lemma 2 | `bigW_spec` | Yes (`n ≥ 5`). |
| Section 3.3, the binary alphabet embeds in every alphabet of size `q ≥ 2` | `theorem3_Mq` | Yes (`Fin 2 ↪ Fin q`, `P_map`, `F_map`). |
| Section 4, the example `w = abcbad`, `x = ab`, `y = cbad` | `section4_example` | Yes: `PL(ab) = 2`, `PL(abcbad) = 2` via `(abcba)(d)`, `PL(cbad) = 4 = PL(x) + PL(xy)`, `PL(abc) = 3`, hence `P(abcbad) > 2`. |
| Section 5, equality case: `PL(w[0:j]) = n` | `PL_take_eq_of_extremal` | Yes. |
| Section 5, equality case: in an optimal factorization the cut is strictly inside a block and `PL(w[0:i']) = n` | `extremal_cut` | Yes (`n ≥ 2`, every optimal factorization `qs ++ p :: rs` whose block `p` contains the cut). |
| Section 5, `M_1(n) = 1`; two letters are necessary and sufficient for `n ≥ 2` | `Mq_one`, `two_letters` | Yes. |
| Section 5, `|W| = 9n - 7` | `length_bigW` | Yes (`n ≥ 1`; the construction is used for `n ≥ 5`). |
| Section 5, minimum length of a binary witness | — | Not formalized (stated as an open problem). |
| Non-vacuity | `table1_three`, `table1_four`, `witness_two`, `theorem3` | The hypotheses of Lemma 2 hold for the pairs of Table 1; `witness_two` gives `P = 2` with a factor of palindromic length `3`, so the hypotheses of `PL_take_eq_of_extremal` and `extremal_cut` are satisfiable; Theorem 3 is existential. Theorem 1 has no hypotheses beyond `i < j ≤ |w|`. |

## Formalization Notes

- **Saarela's lemma.** The paper quotes Lemma 1 from Saarela (WORDS 2017). It is proved here:
  `PL(y) ≤ 1 + PL(qy)` for a palindrome `q` (by strong induction on `|q|`, using that if `q`
  and `qc` are palindromes then `c` is a product of two palindromes), which gives
  `PL(b) ≤ PL(a) + PL(ab)` by induction over an optimal factorization of `a`.
- **Totalized operations.** `PL` is an `sInf` over a nonempty set. `slice w i j` is `ε` when
  `i ≥ j`; `P`, `F` and `P⁻` are `Finset.sup`s (`P⁻(ε) = 0`, never used). The suprema for
  infinite words and `M_q(n)`, `M(n)` live in `ℕ∞`. All subtractions are in `ℕ`: in
  Theorem 1, `max{0, b - 1}` is exactly the truncated `b - 1`, and `PL(w[0:j]) - 1`,
  `2P(w) - 1` are exact because `PL(w[0:j]) ≥ 1` and `P(w) ≥ 1` there; elsewhere `2n - 1`
  appears with `n ≥ 1`.
- **Generalizations.** Theorem 1 (`main_bound`) is stated for every finite word with `n`
  replaced by `P(w)`; the paper's hypotheses `w ≠ ε` and `P(w) = n ≥ 1` follow from
  `i < j ≤ |w|`. `F_le_two_mul_P_sub_one` (the finite part of Corollary 2) also holds for
  `w = ε`. `PL_eq_one_add_min` and `PL_pre_eq_one_add_min` are stated with `IsLeast`.
- **Lower bound in Corollary 2.** The paper combines the upper bound with Saarela's Example 9
  (`M(n) ≥ 2n - 1` for `n ≥ 2`) and `M(1) = 1`. Example 9 is not formalized; `corollary2`
  derives `M(n) ≥ 2n - 1` for all `n ≥ 1` from Theorem 3 (binary words), which the paper
  proves after Corollary 2 using only the upper bound of Corollary 2. There is no circularity:
  `theorem3` uses `F_le_two_mul_P_sub_one`, not `corollary2`.
- **Finite computations.** The values in Section 3.1, Table 1 and Table 2 are computed by
  `table`, a computable implementation of the recurrence (1) whose correctness is proved
  (`table_eq`: `table w = [PL(w[0:0]), …, PL(w[0:|w|])]`), evaluated by `decide +kernel`.
  `P`, `P⁻` and `F` of explicit words are read off from `table` (`P_eq_of_table`,
  `Pminus_eq_of_table`, `PL_eq_of_table'`). No `native_decide` is used.
- **Infinite tail of the period-six words.** The induction `D_s(j + 6) = D_s(j) + 2` for all
  `j ≥ 24` (`D_add_six`) follows the paper: Eq. (1), `L_s(j + 6) = L_s(j)` and
  `L_s(j) ⊆ {1, 2, 3, 4}`, with the base cases `24 ≤ j ≤ 27` from Table 2.
- **Not formalized.** Saarela's Example 9 and the word of Example 11 (only the quoted bound
  `M_2(n + 3) ≥ 2n - 1` is proved, from Theorem 3), the background results of Rukavicka and of
  Frid, Puzynina and Zamboni, Figure 1 (an illustration of Case 2), and the open problem on the
  minimum length of a binary witness.
- **Source check.** No mathematical discrepancy was found. Every entry of Table 1, Table 2 and
  the prefix values for `W = 0010011` was checked by kernel computation and agrees with the
  paper; the phase relations, the indices `J = 3n - 3 ∈ {12, 15, 18, 21}` for `5 ≤ n ≤ 8`, the
  offsets used for `n ≥ 9`, and `|W| = 9n - 7` agree as well.
- **The author's Lean file.** The arXiv source contains the author's own Lean 4 file
  (`anc/SharpFactorPalindromicLength.lean`). This package is a separate formalization with its
  own definitions and proofs; it neither imports nor copies that file (listed under
  `related_formalizations` in `formalization.yaml`).
- **Axioms.** No `sorry`, no `native_decide`; only the standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`).
