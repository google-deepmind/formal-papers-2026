# Synchronized Collatz Seeds with Exact First Hitting Times

Ilakkuvaselvi Manoharan, Independent Researcher, Naperville, Illinois, USA.
[ORCID 0009-0008-8073-5416](https://orcid.org/0009-0008-8073-5416)

## Source & Attribution

[SciLayer preprint, version 1](https://sci-layer.vercel.app/articles/collatz-synchronized-seed-quotas) ·
[Pinned manuscript](https://github.com/ilakkmanoharan/SciLayer/blob/4c6ca97a28369c08eda15646b12806f78b29553b/content/articles/collatz-synchronized-seed-quotas/manuscript.md) ·
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

## Results

A ternary code uses one all-even inverse choice and two odd inverse choices, each
taking six shortcut steps to return to its parent. At depth `d`, a word
of weight `j` returns to 5 after `6*d` shortcuts, with exactly `j` odd
inputs. Its first ordinary iterate equal to 1 occurs at `6*d+j+5`.

`SynchronizedSeeds.lean` checks the shortcut clock, both aligned prefix quotas,
the ordinary first-hit clock and bound, fixed-depth injectivity, and the two
seed size bounds from the paper. The paper also derives the binomial
first-hit distribution by counting words. This package covers the
underlying injectivity and clock lemmas. The conclusions apply to the
generated family.

[Crandall, 1978, Lemma 5.2](https://doi.org/10.1090/S0025-5718-1978-0480321-3)
gives the classical modulo-nine inverse choices. The Lean source ports the
author's [pinned source proof](https://github.com/ilakkmanoharan/open-math-agents/blob/5d524b7bebf29077cbabb9810515fa02963eab81/research/collatz-synchronized-quota/Solution.lean), which was released under
Apache 2.0. OpenAI Codex assisted with proof development, the manuscript,
formalization, and the PaperLib port.

From this directory, run `lake build` using the pinned toolchain. See
[formalization.yaml](formalization.yaml) for the exact declaration list and
[AXIOMS.txt](AXIOMS.txt) for the Lean kernel report.
