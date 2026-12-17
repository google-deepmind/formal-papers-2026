# A Lean Formalization of the Ternary Seven-Cycle’s Least Period

> [!NOTE]
> This formalization is of the December 10, 2026 SciLayer preprint.
> See the [source article](https://sci-layer.vercel.app/articles/ternary-seven-cycle-least-period)
> and [formalization metadata](formalization.yaml).

## Source & Attribution

Ilakkuvaselvi Manoharan, Independent Researcher, Naperville, Illinois, USA,
[ORCID 0009-0008-8073-5416](https://orcid.org/0009-0008-8073-5416).
The source is licensed [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
The Lean formalization is contributed under Apache 2.0. OpenAI Codex assisted with
the port of the author's [original Lean proof](https://github.com/lefttosolve2/open-math-agents/tree/4e15fb470ba9bdfe1077a6d66c31285f8a19b18c/research/ternary-seven-cycle-least-period).

| Source section | Lean declarations in `Papers.manoharan_ternary_seven_cycle_least_period` |
| --- | --- |
| Map | `step`, `branch_divisibility` |
| Theorem and finite trace | `cycle_trace`, `least_period` |

## Formalization Notes

Function iteration gives the successive updates of the stated natural-number map. Each branch
has exact division by three. The trace checks the seven steps from the specified seed 4. In the
least-period proof, `omega` reduces the positive indices below seven to six possibilities, and
`decide` checks each return inequality. Universal entry into the cycle remains open.

The earlier mixed-block paper uses the same map to prove a separate sharp descent criterion.
[Companion formalization](https://github.com/google-deepmind/formal-papers-2026/pull/56)
