/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Multiset.Filter

/-!
# Boolean constraint satisfaction problems

The constraints and subinstances of §2.1 and finite duality (Definition 2.4)
of Wang and Yoshida, arXiv:2609.32357v1.
-/

namespace Papers.arxiv_2609_32357

public section

/-- A Boolean relation with its arity and set of allowed tuples. -/
structure BooleanRelation where
  /-- Number of positions in a tuple. -/
  arity : ℕ
  /-- The set of allowed tuples. -/
  tuples : Finset (Fin arity → Bool)
  deriving DecidableEq

/-- A finite set of Boolean relations. -/
abbrev Language := Finset BooleanRelation

/-- A relation applied to an ordered scope of variables, allowing repeated variables. -/
structure Constraint (V : Type) where
  /-- The relation imposed by the constraint. -/
  relation : BooleanRelation
  /-- The variable in each position of the constraint. -/
  scope : Fin relation.arity → V
  deriving DecidableEq

/-- The variables are given by the type; the multiset distinguishes repeated occurrences. -/
abbrev Instance (V : Type) := Multiset (Constraint V)

namespace Constraint

variable {V : Type}

/-- The set of distinct variables in a constraint. -/
@[expose] def «variables» [DecidableEq V] (c : Constraint V) : Finset V :=
  Finset.univ.image c.scope

/-- Repeated scope variables can only decrease the number of distinct variables. -/
theorem variables_card_le_arity [DecidableEq V] (c : Constraint V) :
    c.variables.card ≤ c.relation.arity := by
  simpa only [«variables», Finset.card_univ, Fintype.card_fin] using
    (Finset.card_image_le (s := Finset.univ) (f := c.scope))

/-- An assignment satisfies the constraint when its scope tuple belongs to the relation. -/
@[expose] def Satisfies (c : Constraint V) (x : V → Bool) : Prop :=
  (fun i => x (c.scope i)) ∈ c.relation.tuples

instance (c : Constraint V) (x : V → Bool) : Decidable (c.Satisfies x) :=
  inferInstanceAs (Decidable ((fun i => x (c.scope i)) ∈ c.relation.tuples))

end Constraint

namespace Instance

variable {V : Type}

/-- A solution satisfies each constraint occurrence. -/
@[expose] def IsSolution (I : Instance V) (x : V → Bool) : Prop :=
  ∀ c ∈ I, c.Satisfies x

/-- An instance is satisfiable when it has a solution. -/
@[expose] def Satisfiable (I : Instance V) : Prop := ∃ x, I.IsSolution x

/-- Membership in the constraint satisfaction problem of the given language. -/
@[expose] def Over (I : Instance V) (Γ : Language) : Prop :=
  ∀ c ∈ I, c.relation ∈ Γ

/-- Number of violated occurrences, counting multiplicity. -/
@[expose] def violations (I : Instance V) (x : V → Bool) : ℕ :=
  (I.filter fun c => ¬ c.Satisfies x).card

/-- Keep constraints whose entire scope lies in the selected variables. Assignments on those
variables extend arbitrarily to the ambient type, preserving satisfiability. -/
@[expose] def inducedOn [DecidableEq V] (I : Instance V) (U : Finset V) : Instance V :=
  I.filter fun c => c.variables ⊆ U

theorem mem_inducedOn [DecidableEq V] {I : Instance V} {U : Finset V} {c : Constraint V} :
    c ∈ I.inducedOn U ↔ c ∈ I ∧ c.variables ⊆ U :=
  Multiset.mem_filter

theorem isSolution_of_le {I J : Instance V} (h : I ≤ J) {x : V → Bool}
    (hx : J.IsSolution x) : I.IsSolution x :=
  fun c hc => hx c (Multiset.mem_of_le h hc)

theorem satisfiable_of_le {I J : Instance V} (h : I ≤ J) (hJ : J.Satisfiable) :
    I.Satisfiable :=
  hJ.imp fun _ hx => isSolution_of_le h hx

theorem over_of_le {I J : Instance V} {Γ : Language} (h : I ≤ J) (hJ : J.Over Γ) :
    I.Over Γ :=
  fun c hc => hJ c (Multiset.mem_of_le h hc)

end Instance

namespace Language

/-- The standing language hypotheses from §2.1. -/
@[expose] def WellFormed (Γ : Language) : Prop :=
  Γ.Nonempty ∧ ∀ R ∈ Γ, 0 < R.arity ∧ R.tuples.Nonempty

/-- The maximum arity of a relation in the language. -/
@[expose] def maxArity (Γ : Language) : ℕ := Γ.sup BooleanRelation.arity

theorem arity_le_maxArity {Γ : Language} {R : BooleanRelation} (hR : R ∈ Γ) :
    R.arity ≤ Γ.maxArity :=
  Finset.le_sup hR

/-- Every relation in the language contains a constant tuple of the given value. -/
@[expose] def ValidAt (Γ : Language) (b : Bool) : Prop :=
  ∀ R ∈ Γ, (fun _ => b) ∈ R.tuples

/-- Definition 2.4: unsatisfiability has a bounded induced variable witness. -/
@[expose] def FiniteDuality (Γ : Language) : Prop :=
  ∃ d : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (I : Instance V),
    I.Over Γ → ¬ I.Satisfiable →
      ∃ U : Finset V, U.card ≤ d ∧ ¬ (I.inducedOn U).Satisfiable

end Language

end

end Papers.arxiv_2609_32357
