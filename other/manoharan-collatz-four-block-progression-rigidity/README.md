# Arithmetic Progression Rigidity for Four Expanding Collatz Blocks

Ilakkuvaselvi Manoharan, Independent Researcher, Naperville, Illinois, USA.
[ORCID 0009-0008-8073-5416](https://orcid.org/0009-0008-8073-5416)

## Source & Attribution

[SciLayer preprint, version 1](https://sci-layer.vercel.app/articles/collatz-four-block-progression-rigidity) ·
[Pinned manuscript](https://github.com/ilakkmanoharan/SciLayer/blob/25303dd9b9678646fbbbf138bc07a1eb33c76090/content/articles/collatz-four-block-progression-rigidity/manuscript.md) ·
[Zenodo version DOI](https://doi.org/10.5281/zenodo.25139713) ·
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

The package builds on the author's [Apache-2.0 Lean companion](https://github.com/ilakkmanoharan/open-math-agents/blob/8eca5a20431a137ea2ccc88fa8451e26dcafb1a7/research/collatz-four-block-rigidity/FourBlockRigidity.lean)
and on the finite-parity viewpoint of [Terras](https://doi.org/10.4064/aa-30-3-241-252).
OpenAI Codex assisted with the research, proof development, manuscript,
and PaperLib port.

## Results

- `allowed_iff_parityWord` identifies the four five-step parity words with
  the four allowed residues modulo 32.
- `midpoint_residues_mod_64` and `midpoint_propagates` verify the paper's
  midpoint lemma. Two surviving blocks force the three starts to agree
  modulo 64. One block sends the gap `32q` to `81q`.
- `surviving_progression_gap_quotient` makes the normalized gap theorem
  explicit in the paper's notation. Survival through `b+1` blocks forces
  `32^b` to divide the gap, and the quotient is 0, 12, or 20 modulo 32.
  `surviving_progression_gap` gives the resulting `4 * 32^b` divisibility.
- `infinite_surviving_progression_gap_zero` verifies the all-depth
  corollary. At depth one, examples exhibit both nonconstant gap classes.

## Formalization Notes

The all-depth progression count and optimality of the common divisor are
proved in the paper. The existence of a single infinite survivor and
the Collatz conjecture remain open.

From this directory, run `lake build` with the pinned toolchain. See
[formalization.yaml](formalization.yaml) and [AXIOMS.txt](AXIOMS.txt) for
the exact declarations and Lean kernel report.
