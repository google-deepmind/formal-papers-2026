module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jake Brukhman, "An elementary proof of Thomassé's directed path conjecture", arXiv:2612.09406
(v1), https://arxiv.org/abs/2612.09406. Original paper copyright (c) 2026 Jake Brukhman,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/
public import Papers.arxiv_2612_09406.Support
public import Papers.arxiv_2612_09406.Prefix
public import Papers.arxiv_2612_09406.Starts
public import Papers.arxiv_2612_09406.Intervals

/-!
# The contradiction

Combining Sections 3-7 of `arXiv:2612.09406v1`: the `Setting` of the proof by contradiction is
inconsistent.
-/

public section

namespace Papers.arxiv_2612_09406

variable {V : Type*} [Fintype V] {G : Digraph V} [DecidableRel G.Adj] {d : ℕ}

/-- Sections 3-7: the standing hypotheses of the proof by contradiction cannot hold. -/
theorem setting_false (hS : Setting G d) : False := by
  classical
  obtain ⟨a, F, W, hT⟩ := exists_threshold hS
  obtain ⟨P, σ, h, k, b, p, hP⟩ := exists_prefix hS hT
  obtain ⟨A, Y, hY⟩ := exists_spares hS hT hP
  exact spares_false hS.oriented hY

end Papers.arxiv_2612_09406
