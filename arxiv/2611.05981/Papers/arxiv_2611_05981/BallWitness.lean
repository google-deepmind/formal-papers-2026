module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/


public import Papers.arxiv_2611_05981.BallCode

/-!
# A labelled copy of a finite truncation

Rows name clause occurrences, so the certificate also records multiplicities. The active
set allows one to remove the rows exposed at a root and recurse on the remaining rows.
-/

namespace Papers.arxiv_2611_05981.BallLimit

public section

noncomputable section

open Finset GraphLaw Augmentation TreeUpdate PoissonTree

variable {n m d : ℕ}

/-- A labelled copy of the tree inside an indexed draw. All incidences at variables
strictly before the boundary are accounted for among the active rows. -/
structure Chart (F : FormulaDraw n (d + 1) m) (I : Finset (Fin m)) (r : ℕ) where
  /-- Tree degrees and marks. -/
  ω : Sample d (Signs d)
  /-- Variable labels in the formula. -/
  lab : Node d → Fin n
  /-- Clause occurrence indices. -/
  row : ↥(clauses ω r) → Fin m
  inj : Set.InjOn lab (ball ω r)
  distinct : Function.Injective row
  active : ∀ c, row c ∈ I
  incidence : ∀ c u, u ∈ (F (row c)).1.val ↔
    ∃ i, lab (scope c.val.1 c.val.2 i) = u
  marks : ∀ c i, wrong (F (row c)) (lab (scope c.val.1 c.val.2 i)) =
    flatten d ((ω c.val.1).2 c.val.2) i
  closed : ∀ a ∈ ball ω r, a.length < r → ∀ j ∈ I, lab a ∈ (F j).1.val → ∃ c, row c = j

end

end

end Papers.arxiv_2611_05981.BallLimit
