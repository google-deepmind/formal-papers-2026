# Formalization of arXiv:2612.02492 — *Every finite p-group is a Černý group*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`; no `sorry`, no custom axioms) of Xinping Su, *Every finite p-group is a Černý group*, [arXiv:2612.02492](https://arxiv.org/abs/2612.02492) (`arXiv:2612.02492v1`), built on `Mathlib` (`lake build`).

**Scope**: All mathematical content of Sections 1–3 is formalized: Theorem 1 (including the remark after it on right translations and the group of order one), Lemmas 2–5, and the proof of Theorem 1 (the grouping argument). The full-cycle case, for which the paper cites Dubuc's theorem, is proved inside this package rather than cited (see `## Formalization Notes`). Section 4 (*Formal verification*) describes the author's own Lean development and contains no mathematical claims; it is not formalized, and no code from that development is used here.

## Source & Attribution

- **Title**: *Every finite p-group is a Černý group*
- **Author(s)**: Xinping Su
- **Copyright**: Copyright © 2026 Xinping Su (retained under CC BY 4.0).
- **Source**: [arXiv:2612.02492](https://arxiv.org/abs/2612.02492) (`arXiv:2612.02492v1`)
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see the [legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint, translating and formalizing its mathematical statements and proofs into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Setting

An automaton on a state type `Q` with alphabet `K` is a map `δ : K → Q → Q`. The alphabet is arbitrary (not necessarily finite), so the translation letters may be accompanied by arbitrary further transformations of the states. Words are lists `List K`, read from left to right (`run δ w x` is the state `xw` of the paper). A word `w` is a reset word (`IsResetWord δ w`) if `run δ w` is constant, and the automaton is synchronizing (`IsSynchronizing δ`) if it has a reset word. For a finite set `S` of states, `pre δ w S` is the inverse image `w⁻¹(S) = {x : xw ∈ S}`. For a group `G`, the hypothesis that the alphabet contains the left translations by a generating set `A` is

```lean
(hA : Subgroup.closure A = ⊤) (hletter : ∀ a ∈ A, ∃ c, ∀ x, δ c x = a * x)
```

and `transDiam δ A` is the directed diameter `D` of the paper.

## Main Result

```lean
theorem Papers.arxiv_2612_02492.cerny_pGroup {p : ℕ} [Fact p.Prime] {K G : Type*} [Group G]
    [Fintype G] {δ : K → G → G} {A : Set G} (hG : IsPGroup p G)
    (hA : Subgroup.closure A = ⊤) (hletter : ∀ a ∈ A, ∃ c, ∀ x, δ c x = a * x)
    (hsync : IsSynchronizing δ) :
    ∃ w : List K, IsResetWord δ w ∧ w.length ≤ (Fintype.card G - 1) ^ 2
```

## Section Map

| Paper section | Lean module(s) | Content |
| :--- | :--- | :--- |
| Sec. 1, *The result* | `Papers.arxiv_2612_02492.Main` | Theorem 1; right-translation form; group of order one |
| Sec. 2, *Two extension estimates* (notation) | `Papers.arxiv_2612_02492.Basic` | `run`, `pre`, `IsResetWord`, `IsSynchronizing`, translation words, `transDiam` |
| Sec. 2, Lemma 2 | `Papers.arxiv_2612_02492.ModuleSpan` | translates of a set of size prime to `p` span `𝔽_p^X` |
| Sec. 2, Lemma 3 | `Papers.arxiv_2612_02492.Fast` | extension of length at most `D + 1` |
| Sec. 2, Lemma 4 | `Papers.arxiv_2612_02492.Slow`, `Papers.arxiv_2612_02492.Krylov` | extension of length at most `D + n - 1` (Krylov-space argument) |
| Sec. 3, Lemma 5 | `Papers.arxiv_2612_02492.Diameter` | coset bound `D ≤ h + n/h - 2 ≤ n/2` |
| Sec. 3, proof of Theorem 1 | `Papers.arxiv_2612_02492.Main` | grouping argument and case split |
| Sec. 3, full-cycle case (Dubuc) | `Papers.arxiv_2612_02492.Pencil`, `Papers.arxiv_2612_02492.Circular` | extension of length at most `n` when a generator has order `n` |
| Sec. 4, *Formal verification* | — | description of the author's Lean code; no mathematical claim |

## Paper-to-Lean Correspondence

All declarations below are in namespace `Papers.arxiv_2612_02492`.

| Paper item (`arXiv:2612.02492v1`) | Lean declaration | Faithful? | Notes |
| :--- | :--- | :--- | :--- |
| Notation of Sec. 2: `xw`, `w⁻¹(S)`, reset words, synchronizing automata | `run`, `pre`, `pre_append`, `IsResetWord`, `IsSynchronizing` | yes | |
| Directed diameter `D` (Sec. 2) | `transDiam`, `hasTransWord_transDiam'`, `transDiam_le_card` | yes | defined as the least `D` such that every `g` has a translation word of length `≤ D` (Note 3) |
| Lemma 2 | `span_translates_eq_top`, `eq_zero_of_sum_translates` | yes | the second form is the paper's "common annihilator `U` is `0`" |
| Lemma 3 | `exists_fast_extension` | yes (equivalent hypotheses) | Note 4 |
| Lemma 4 | `exists_slow_extension` | yes | length bound stated as `|w| + 1 ≤ D + n`; Note 5 |
| Lemma 5 | `transDiam_le_of_orderOf` | yes | stated as `D + 2 ≤ h + n / h` and `2 * D ≤ n`; Note 6 |
| Theorem 1 | `cerny_pGroup`, `cerny_of_card_eq_pow` | yes (slightly more general) | Notes 1, 2 |
| Remark after Theorem 1: right translations | `cerny_pGroup_right` | yes | proved by relabelling states via inversion, as indicated in the paper |
| Remark after Theorem 1: group of order one | `cerny_pGroup` (case `Subsingleton G`) | yes | the empty word |
| Proof of Theorem 1, full-cycle case (Dubuc's theorem) | `exists_circular_extension`, `exists_escape` | proved, not cited | Note 7 |
| Proof of Theorem 1, `2D ≤ n` otherwise | `two_mul_transDiam_le`, `exists_mem_ne_one` | yes | |
| Proof of Theorem 1, grouping of extensions (cost `≤ n` per state gained) | `exists_step_of_transDiam`, `exists_step`, `exists_pre_eq_univ`, `exists_reset_of_step` | yes | total length `1 + n(n - 2) = (n - 1)²` |
| Non-vacuity of the hypotheses of Theorem 1 | `example` at the end of `Main.lean` | — | the group of order 2 with all translations and a constant letter |

## Formalization Notes

No errors were found in the paper. The following choices and generalizations are recorded for transparency.

1. **Hypotheses of Theorem 1.** The paper assumes `|G| = p^e` with `e ≥ 1`. The main statement `cerny_pGroup` assumes `IsPGroup p G` for a finite group `G`, which also covers the group of order one (handled by the empty word, as remarked in the paper). `cerny_of_card_eq_pow` restates the theorem with the hypothesis `Fintype.card G = p ^ e`; the hypothesis `e ≥ 1` is not needed and is omitted. The bound `(Fintype.card G - 1) ^ 2` uses natural-number subtraction, which is harmless since `Fintype.card G ≥ 1`.
2. **Alphabet.** The alphabet type `K` is arbitrary, matching "adjoin arbitrary transformations". The proof reduces to the finite alphabet `Set.range δ` of transformations actually used (`isSynchronizing_range`, `exists_word_of_range`), and transfers the reset word back with the same length.
3. **Directed diameter.** `transDiam δ A` is defined as `sInf {D | ∀ g, HasTransWord δ A D g}`, i.e. the least `D` such that every `g` is the action of a word of length at most `D` over the translation letters; this equals the maximum over `g` of the least such length. Under the hypotheses `hA`, `hletter` the set is nonempty (`exists_transDiam_bound`), so the `sInf` is attained.
4. **Lemma 3.** The paper assumes `S` nonempty and proper. `exists_fast_extension` instead assumes that `G` is nontrivial and `p ∤ |S|`. These are equivalent: for nontrivial `G`, `p` divides `|G|` and `|∅| = 0`, so `p ∤ |S|` already forces `S` to be nonempty and proper; and the nontriviality is implicit in the paper because a proper nonempty subset exists.
5. **Lemma 4.** The paper works with the real-valued functions `f_g(x) = 1_S(gx) - |S|/n`. The formalization uses rational-valued functions scaled by `n`, namely `n · 1_S(gx) - |S|`, to avoid division; the spans `V_t` and all sign arguments are unchanged. As in the paper, Lemma 4 does not use that `G` is a `p`-group.
6. **Lemma 5.** The inequalities `D ≤ h + n/h - 2 ≤ n/2` are stated without truncated subtraction or division by `2`, as `D + 2 ≤ h + n / h` and `2 * D ≤ n`; here `h ∣ n`, so `n / h` is exact.
7. **The full-cycle case.** When a generator has order `n`, the paper invokes Dubuc's theorem (Dubuc 1998) on circular automata. Instead of citing it, the formalization proves directly the estimate that the grouping argument needs: if some letter acts as left multiplication by an element of order `n`, then every nonempty proper `S ⊆ G` has an extension of length at most `n` (`exists_circular_extension`). The proof uses a weighted counting function on words and the characteristic polynomial `1 + X + ⋯ + X^(n-1)` of the reduced full-cycle matrix (`exists_escape` in `Pencil.lean`). Combined with the grouping argument, this gives the bound `(n - 1)²` in this case. Dubuc's theorem itself (for arbitrary circular automata) is not stated.
8. **Finiteness and decidability.** States are a `Fintype` group; decidable equality is used internally only (`classical`).