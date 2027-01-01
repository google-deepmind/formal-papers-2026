# An Eventually Periodic Extension Theorem for Generalized Lyndon Words

> This package targets the specific version in [formalization.yaml](formalization.yaml): [Hexagon 2612.05310v1](https://hexagonmath.org/2612.05310v1).

For any alphabet, comparisons restart at order index zero. Given a finite generalized Lyndon word of length at least two, choose any nontrivial rotation giving the longest common prefix and repeat the suffix at its cut. Every positive shift of the resulting word loses at a first disagreement by position `m − 2` (zero-based). The displayed period `m − j` need not be minimal.

## Source & Attribution

Chunqing Liu and Chuyu Liu, *An Eventually Periodic Extension Theorem for Generalized Lyndon Words*, [version 1](https://hexagonmath.org/2612.05310v1), [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The original question is [Burcroff and Winsor (2019), §7, Conjecture 1](https://arxiv.org/pdf/1905.04746v2#page=13), not the proving paper. The author-contributed package adapts the authors' [Apache-2.0 companion source](https://github.com/smilexiaoyu/LiuLiuMath-Research/tree/10a22bb62c673ce3c5a1f54615156c952d777ad2/works/burcroff-winsor-lyndon-extension/verification), with additional proof statements and arguments. This package is Apache-2.0. The source manuscript describes ChatGPT Pro assistance with exploration, drafting and the original formalization. AI also assisted in generating this package; no machine is a credited author.

## Source-to-Lean concordance

Namespace: `Papers.liu_liu_lyndon_extension`. Source: [Main.lean](Papers/liu_liu_lyndon_extension/Main.lean).

| Source | Lean declarations in this package |
|---|---|
| §2 finite / infinite generalized Lyndon predicates | Reuses the original `List.IsGenLyndon`, `InfiniteWord.IsInfGenLyndon`, `List.periodicWord`, `List.posLt`. |
| Theorem 1: longest rotation agreement, tied maximizers included | `IsMaxCut`, `exists_maxCut`, `extension_at_every_maxCut`. `IsMaxCut` depends on the input word, not on an order family. |
| Explicit extension, period and periodic shadow | `tailWord`; `extension_at_every_maxCut` gives the original prefix, `x (m+t) = x (j+t)` and agreement below `m+L`. |
| Corollary 2: Burcroff–Winsor conjecture | `extension`, with conclusion exactly `InfiniteWord.BurcroffWinsorConjecture`. |
| §3 compatibility with other order families | `order_uniform_extension`: the same fixed tail, not a new existential witness. |
| §3 uniform first-discrepancy bound | `maxCut_le_length_sub_two`, `every_shift_wins_by_length_sub_two`: all positive shifts, not just proper rotations. |
| Nonvacuity | `nonvacuous_binary` exhibits an input of length two. |

## Formalization Notes

This exact formalization was verified against the pinned Lean 4.37.0 and PaperLib dependencies. The prescribed package build, PaperLib linter-library build, `runLinter`, `module-system`, package-wide axiom audit, source-option check, and metadata validation all passed. The package-wide audit checked 33 declarations and found only `propext`, `Classical.choice`, and `Quot.sound`, with no PaperLib megatheorem dependencies. Seven public endpoints were checked separately and the same source was re-elaborated with `--trust=0`. The same source also compiles under the earlier Lean 4.36.0 companion dependencies, where all six separate proof checkers accepted a fresh export of the seven endpoints. A new 4.37.0 export of the same seven endpoints has also passed all six independent checkers. A resource-efficient driver called the installed official LeanExport serializer unchanged, varying only initial capacities of empty hash maps; the standard and resource-efficient drivers produced byte-identical results on a core test. An independent scan checked every requested theorem root and all exported constant references. No external approval or upstream CI is asserted. The fixed set of admissible rotations is nonempty for length at least two. The positivity and properness of `j` guard the truncated subtraction and the modulus in the theorem. The tail definition itself is total; no claim is made for invalid cuts. The source's alternating-order example is illustrative.

## Reproduction

The toolchain is Lean 4.37.0 with [PaperLib v4.37.0](https://github.com/google-deepmind/formal-papers/tree/7f25530861ff70bbdf0eaaf1e2710275dd63c378); all transitive revisions are recorded in the lockfile. Use an already matching, approved dependency cache. From this directory run the standard year-package checks:

```sh
lake build --no-ansi -q
lake exe runLinter --no-build Papers.liu_liu_lyndon_extension
lake exe module-system Papers.liu_liu_lyndon_extension
lake exe axioms --root Papers
```

Also run the current year-CI static checks, kernel check and verification gates according to the [project instructions](https://github.com/google-deepmind/formal-papers/blob/main/CONTRIBUTING.md). The checks listed above have passed locally on the pinned target; upstream repository CI and review are distinct and are not claimed here.
