# Formalization of `arxiv:2612.16887`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Abisek Dewan, *A Short Combinatorial Proof of the Eventown Theorem*,
`arXiv:2612.16887v1`. The Eventown theorem (Berlekamp 1969, Graver 1975) says that a family
`ℱ` of subsets of `[n]` in which `|A ∩ B|` is even for all `A, B ∈ ℱ` (including `A = B`) has
at most `2 ^ ⌊n/2⌋` members, and that this bound is sharp. The paper replaces the classical
linear-algebra argument over `𝔽₂` by a direct combinatorial proof using inclusion-minimal
distinguishing sets; that combinatorial proof is what is formalized here.

## Source & Attribution

- **Title**: *A Short Combinatorial Proof of the Eventown Theorem*
- **Author(s)**: Abisek Dewan
- **Copyright**: Copyright © 2026 Abisek Dewan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2612.16887 (`arXiv:2612.16887v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Lean 4 formalization license:** Apache-2.0.

## Main Results

| Source Result | Lean Declaration |
| :--- | :--- |
| Eventown theorem (Section 2, unnumbered): bound and sharpness | `Papers.arxiv_2612_16887.eventown_theorem` |
| Berlekamp–Graver bound for Eventown families as defined in Section 1 | `Papers.arxiv_2612_16887.card_le_of_even_card_of_even_card_inter` |

## Section Map

| Module | Content |
| :--- | :--- |
| `Papers/arxiv_2612_16887/Defs.lean` | Section 2 definitions: trace, distinguishing set, inclusion-minimal distinguishing set |
| `Papers/arxiv_2612_16887/Bound.lean` | Section 2 proof of the upper bound, split into the steps of the paper |
| `Papers/arxiv_2612_16887/Main.lean` | Section 2 Eventown theorem (bound + sharpness), Section 1 form of the bound, non-vacuity example |

## Paper-to-Lean Correspondence

All declarations below are in namespace `Papers.arxiv_2612_16887` unless prefixed with
`PaperLib.`. The paper has no numbered statements; the compiled document contains one
unnumbered theorem ("Eventown theorem") and an acknowledgement.

| Paper item | Lean declaration | Notes |
| :--- | :--- | :--- |
| Section 1, definition of an Eventown family (even sizes, even pairwise intersections of distinct members) | `PaperLib.ZMod2Space.IsEventown`, `PaperLib.ZMod2Space.isEventown_iff_even_card_and_pairwise` | Reused from PaperLib. PaperLib's `IsEventown` is the "including `A = B`" form of Section 2; the cited lemma is the equivalence with the Section 1 form. |
| Section 1, bound `|𝒜| ≤ 2^⌊n/2⌋` for Eventown families (Berlekamp, Graver) | `card_le_of_even_card_of_even_card_inter` | Derived from `eventown_theorem`, that is, from the paper's combinatorial proof. |
| Section 1, construction (all unions of `⌊n/2⌋` disjoint pairs) | `PaperLib.ZMod2Space.exists_eventown_card_eq` (`PaperLib.ZMod2Space.canonicalEventown`) | Reused from PaperLib with the pairs `{2k, 2k + 1}`; used for the sharpness half of `eventown_theorem`. |
| Section 2, trace of `A` on `S` | `trace` | `A ∩ S`. |
| Section 2, `S` distinguishes `ℱ` | `Distinguishes` | Distinct members have distinct traces. |
| Section 2, inclusion-minimal distinguishing set | `IsInclusionMinimalDistinguishing` | Distinguishes, and no proper subset distinguishes. |
| Section 2, symmetric difference `A △ B` | Mathlib `symmDiff` | |
| Eventown theorem (Section 2) | `eventown_theorem` | Conjunction of the upper bound and sharpness, over the ground set `Fin n`. |
| Proof: an inclusion-minimal distinguishing `S` exists since `[n]` distinguishes `ℱ` | `distinguishes_univ`, `exists_isInclusionMinimalDistinguishing` | |
| Proof: displayed identity `|C ∩ D| = |C ∩ A| + |C ∩ B| - 2|C ∩ A ∩ B|` | `card_inter_symmDiff_add` | Stated additively to avoid truncated subtraction on `ℕ`. |
| Proof: `|C ∩ D| ≡ 0 (mod 2)` for all `C ∈ ℱ` | `even_card_inter_symmDiff` | |
| Proof: `S \ {x}` still distinguishes `ℱ` for `x ∈ D` | `card_inter_eq_card_inter_erase_add`, `distinguishes_erase` | |
| Proof: the claim that `T = [n] \ S` distinguishes `ℱ` | `distinguishes_compl` | |
| Proof: displayed chain `|ℱ| ≤ 2^min(|S|, n - |S|) ≤ 2^⌊n/2⌋` | `card_le_two_pow_of_distinguishes`, `card_le_two_pow_min`, `card_le_two_pow_half` | `card_le_two_pow_half` works for any finite ground type. |

## Formalization Notes

- **Ground set.** `[n] = {1, …, n}` is modelled by `Fin n` (that is, `{0, …, n - 1}`), and
  `⌊n/2⌋` by natural-number division `n / 2`. The proof lemmas in `Bound.lean` are stated
  for an arbitrary finite type with decidable equality; `card_le_two_pow_min` uses
  `Fintype.card α - S.card`, which is the exact size of the complement because `S` is a
  subset of the ground set.
- **Reuse of PaperLib.** PaperLib already contains the Eventown definition and the
  extremal construction of Section 1 (module
  `PaperLib.Data.ZMod.BinarySpace.ParityOrthogonality`). This package reuses them rather
  than redefining them. PaperLib also contains a linear-algebraic proof of the Eventown
  bound (`PaperLib.ZMod2Space.eventown_card_le`); this package does **not** use it. The
  upper bound in `eventown_theorem` is proved by the paper's combinatorial argument.
- **Not formalized (cited results).** The Introduction mentions Berlekamp's Oddtown
  theorem, Petrov's counting proof of it, Sgall's restricted-intersection result, and
  Lemma 2.1 of Banerjee and Dewan. The paper cites these and does not prove them, so they
  are not part of this formalization.
- **Source discrepancies.** None found. Every step of the proof in Section 2 was formalized
  as stated.
- **Non-vacuity.** The sharpness half of `eventown_theorem` gives, for every `n`, a family
  that satisfies the hypothesis and has `2 ^ ⌊n/2⌋` members. `Main.lean` also has a
  concrete `example` for `n = 5`.