module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jake Brukhman, "An elementary proof of Thomassé's directed path conjecture", arXiv:2612.09406
(v1), https://arxiv.org/abs/2612.09406. Original paper copyright (c) 2026 Jake Brukhman,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/
public import Papers.arxiv_2612_09406.Endpoints
public import Papers.arxiv_2612_09406.Connector
public import Papers.arxiv_2612_09406.Setting
public import Papers.arxiv_2612_09406.SupportAux

/-!
# Extremal systems and their support (Section 3)

Section 3 of `arXiv:2612.09406v1`: in the `Setting`, some system has order greater than `2d`
(step "Some system has order greater than `2d`"); the threshold `a` with `3 ≤ a ≤ d - 2`; the
reserved set `F` of order-`a` cycles of a system minimizing their number; and the support `W` of
a largest legal system outside `F`, the ends of whose legal systems keep all their outneighbors
in `W`. The average-outdegree bound shows that `W` admits no cover by long cycles.
-/

public section

namespace Papers.arxiv_2612_09406

open Finset Equiv

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj] {d : ℕ}

/-- Section 3, step "Some system has order greater than `2d`". -/
theorem exists_big_system (hS : Setting G d) : ∃ s : Sys V, s.Valid G ∧ 2 * d < #s.supp := by
  exact support_exists_big_system hS

/-- Section 3: the threshold, the reserved set `F` and the support `W`. -/
theorem exists_threshold (hS : Setting G d) : ∃ a F W, Threshold G d a F W := by
  exact support_exists_threshold hS

end Papers.arxiv_2612_09406
