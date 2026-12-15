/-
Copyright (c) 2026 Ilakkuvaselvi Manoharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ilakkuvaselvi Manoharan
-/
module

public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

/-!
# A clause lower bound for the hidden-selector projection

Source paper attribution (adapted work): Ilakkuvaselvi Manoharan,
*Residual Compression in SAT Search and the P versus NP Problem*,
Preprints.org (2026), DOI 10.20944/preprints202612.0693.v1, Section 4, CC BY 4.0.
-/

public section

namespace Papers.manoharan_residual_compression_sat.HiddenSelectors

/-- Index a visible variable by its pair and its side in that pair. -/
abbrev Visible (m : Nat) := Fin m × Bool

/-- The Boolean valuation satisfies at least one literal of the clause. -/
def ClauseHolds {m : Nat} (a : Visible m → Bool) (c : List (Visible m × Bool)) : Prop :=
  ∃ l ∈ c, a l.1 = l.2

/-- The Boolean valuation satisfies every clause. -/
def CnfHolds {m : Nat} (a : Visible m → Bool)
    (f : List (List (Visible m × Bool))) : Prop :=
  ∀ c ∈ f, ClauseHolds a c

/-- The disjunction of the conjunctions of the two bits in each pair. -/
def PairProjection {m : Nat} (a : Visible m → Bool) : Prop :=
  ∃ i : Fin m, a (i, false) = true ∧ a (i, true) = true

private def critical {m : Nat} (p : Fin m → Bool) (v : Visible m) : Bool :=
  v.2 == p v.1

private theorem critical_rejected {m : Nat} (p : Fin m → Bool) :
    ¬ PairProjection (critical p) := by
  rintro ⟨i, hl, hr⟩
  cases hp : p i <;> simp_all [critical]

/-- Each critical valuation must be rejected by a different clause of any
equivalent CNF over the visible variables alone. -/
theorem projection_clause_lower_bound {m : Nat}
    (f : List (List (Visible m × Bool)))
    (equiv : ∀ a, CnfHolds a f ↔ PairProjection a) :
    2 ^ m ≤ f.length := by
  classical
  have existsRejection (p : Fin m → Bool) :
      ∃ j : Fin f.length, ¬ ClauseHolds (critical p) f[j] := by
    by_contra h
    apply critical_rejected p
    apply (equiv (critical p)).mp
    intro c hc
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    by_contra notHolds
    exact h ⟨⟨j, hj⟩, notHolds⟩
  choose reject rejects using existsRejection
  have inj : Function.Injective reject := by
    intro p q same
    by_contra different
    have hasDifference : ∃ i, p i ≠ q i := by
      by_contra h
      apply different
      funext i
      by_contra hi
      exact h ⟨i, hi⟩
    obtain ⟨i, atPair⟩ := hasDifference
    let completed (v : Visible m) := if v.1 = i then true else critical p v
    have completion : PairProjection completed := ⟨i, by simp [completed]⟩
    have witness := (equiv completed).mpr completion f[reject p] (List.getElem_mem _)
    obtain ⟨l, member, trueLiteral⟩ := witness
    by_cases inPair : l.1.1 = i
    · have valuesDiffer : critical p l.1 ≠ critical q l.1 := by
        obtain ⟨⟨j, b⟩, s⟩ := l
        change j = i at inPair
        subst j
        cases hp : p i <;> cases hq : q i <;> cases b <;> simp_all [critical]
      by_cases pSatisfies : critical p l.1 = l.2
      · exact rejects p ⟨l, member, pSatisfies⟩
      · have qSatisfies : critical q l.1 = l.2 := by
          cases hp : critical p l.1 <;> cases hq : critical q l.1 <;>
            cases hl : l.2 <;> simp_all
        have sameClause := congrArg (fun j : Fin f.length => f.get j) same
        have memberQ : l ∈ f[reject q] := by
          change l ∈ f.get (reject q)
          rw [← sameClause]
          exact member
        exact rejects q ⟨l, memberQ, qSatisfies⟩
    · exact rejects p ⟨l, member, by simpa [completed, inPair] using trueLiteral⟩
  have card := Fintype.card_le_of_injective reject inj
  simpa using card

/-- Two unit clauses implement the projection for one visible pair. -/
theorem one_pair_projection (a : Visible 1 → Bool) :
    CnfHolds a [[((0, false), true)], [((0, true), true)]] ↔
      PairProjection a := by
  simp only [CnfHolds, ClauseHolds, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, exists_eq_left, PairProjection]
  constructor
  · exact fun h => ⟨0, h⟩
  · intro h
    rcases h with ⟨i, hi⟩
    simpa [Fin.eq_zero i] using hi

end Papers.manoharan_residual_compression_sat.HiddenSelectors
