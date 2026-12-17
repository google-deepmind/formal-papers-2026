# A Shorter Lean Proof of Syracuse Inverse-Word Source Injection

Ilakkuvaselvi Manoharan, Independent Researcher, Naperville, Illinois, USA.
[ORCID 0009-0008-8073-5416](https://orcid.org/0009-0008-8073-5416)

## Source & Attribution

[SciLayer preprint, version 1](https://sci-layer.vercel.app/articles/syracuse-inverse-word-source-injection) ·
[Pinned manuscript](https://github.com/ilakkmanoharan/SciLayer/blob/76420f5a6dc5e08a58dba02308abbcc06f04b12b/content/articles/syracuse-inverse-word-source-injection/manuscript.md) ·
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

The formalization ports Manoharan's [pinned shorter proof](https://github.com/ilakkmanoharan/open-math-agents/blob/3dc88059cb959c7998ef93d61eaf019b36081ddf/proofs/CollatzConjecture.collatz_conjecture.R3.H2.R1.H3.R4.H2.R1.H2.R1.H2.lean) from
[Left to Solve #291789](https://github.com/lefttosolve2/open-math-agents/pull/291789). Its Apache-2.0 source credits
`@Twalways` for the [registered reduction and exact H2](https://github.com/lefttosolve2/open-math-agents/blob/55cdf5e46e607ff7f35c31900bf03ecd94a84717/reductions/CollatzConjecture.collatz_conjecture.R3.H2.R1.H3.R4.H2.R1.H2.R1.lean#L53-L75).
The original complete H2 proof is [PR #145708 by `@Twalways`](https://github.com/lefttosolve2/open-math-agents/pull/145708).
GitHub records `@1-13rm0d` as the opener of
[PR #265230, which accepted that proof](https://github.com/lefttosolve2/open-math-agents/pull/265230). The paper credits the broader framework to Lech Mazur
and cites [Tao's Syracuse iteration formula](https://doi.org/10.1017/fmp.2022.8).
OpenAI Codex assisted with the proof organization, manuscript, verification
and PaperLib port.

## Results

- `equation_to_chain`, `chain_to_equation`, and `chain_replay` connect
  the affine endpoint equation with labelled odd-to-odd steps and the
  registered replay.
- `label_unique` and `chain_unique` prove uniqueness of exponents and
  words for a nonperiodic destination.
- `admissibleSourceFamily` verifies the proof's exact finite weight transfer
  with explicit admissibility, dyadic window and nonperiodicity premises.
- `exactH2` gives the original registered unaltered statement. Its type
  matches the exact pinned statement copied independently in the kernel audit.

## Formalization Notes

The paper's 31.4% reduction was measured on the original Left to Solve
replacement. The PaperLib port exposes the underlying declarations
in a standalone module. The existence of sufficiently large admissible
families remains the independent registered hypothesis H3.

From this directory, run `lake build` with the pinned toolchain. See
[formalization.yaml](formalization.yaml) and [AXIOMS.txt](AXIOMS.txt) for
the exact declarations and Lean kernel report.
