/-
Copyright (c) 2026 WEIWENLAN. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WEIWENLAN
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abisek Dewan, "A Short Combinatorial Proof
   of the Eventown Theorem", arXiv:2612.16887 (v1), https://arxiv.org/abs/2612.16887. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Data.Fintype.Card

/-!
# Traces and distinguishing sets

Definitions from Section 2 of arXiv:2612.16887v1 (A. Dewan,
*A Short Combinatorial Proof of the Eventown Theorem*).

* `trace`: the trace `A ∩ S` of `A` on `S` (Section 2).
* `Distinguishes`: `S` distinguishes a family if distinct members have distinct traces
  on `S` (Section 2).
* `IsInclusionMinimalDistinguishing`: `S` distinguishes the family and no proper subset
  of `S` does (Section 2).

The ground set `[n]` of the paper is modelled by `Fin n`; the general definitions below
work over an arbitrary type `α` with decidable equality.
-/

public section

namespace Papers.arxiv_2612_16887

open Finset

variable {α : Type*} [DecidableEq α]

/-- Section 2: the *trace* of `A` on `S` is `A ∩ S`. -/
@[expose] def trace (A S : Finset α) : Finset α := A ∩ S

theorem trace_eq (A S : Finset α) : trace A S = A ∩ S := rfl

/-- Section 2: `S` *distinguishes* the family `ℱ` if distinct members of `ℱ` have distinct
traces on `S`. -/
@[expose] def Distinguishes (ℱ : Finset (Finset α)) (S : Finset α) : Prop :=
  ∀ A ∈ ℱ, ∀ B ∈ ℱ, trace A S = trace B S → A = B

/-- Section 2: `S` is an *inclusion-minimal* set distinguishing `ℱ` if `S` distinguishes
`ℱ` and no proper subset of `S` distinguishes `ℱ`. -/
structure IsInclusionMinimalDistinguishing (ℱ : Finset (Finset α)) (S : Finset α) :
    Prop where
  /-- `S` distinguishes `ℱ`. -/
  distinguishes : Distinguishes ℱ S
  /-- No proper subset of `S` distinguishes `ℱ`. -/
  minimal : ∀ S' ⊂ S, ¬ Distinguishes ℱ S'

end Papers.arxiv_2612_16887
