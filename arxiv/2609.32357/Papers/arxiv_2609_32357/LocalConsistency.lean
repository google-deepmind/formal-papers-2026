/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.CSP
import Mathlib.Tactic

/-!
# Local consistency and width

Definitions 2.7 and 2.8 of arXiv:2609.32357v1, using partial assignments
on finite subsets of the instance's variable set.
-/

namespace Papers.arxiv_2609_32357

public section

/-- An assignment defined on a subset of the instance's variables. -/
structure PartialAssignment (V : Type) where
  /-- Domain of the partial assignment. -/
  domain : Finset V
  /-- Value assigned to a variable in the domain. -/
  value : ↥domain → Bool

namespace PartialAssignment

variable {V : Type}

/-- Restrict an assignment to a subset of its domain. -/
@[expose] def restrict (p : PartialAssignment V) (U : Finset V)
    (hU : U ⊆ p.domain) : PartialAssignment V :=
  ⟨U, fun v => p.value ⟨v.val, hU v.property⟩⟩

/-- Extend to the whole variable set by assigning false outside the domain. -/
@[expose] def fill [DecidableEq V] (p : PartialAssignment V) (v : V) : Bool :=
  if hv : v ∈ p.domain then p.value ⟨v, hv⟩ else false

/-- Every constraint contained in the assignment's domain is satisfied. -/
@[expose] def LocallySatisfying [DecidableEq V] (p : PartialAssignment V)
    (I : Instance V) : Prop :=
  (I.inducedOn p.domain).IsSolution p.fill

/-- The extension has the same values on the smaller domain. -/
@[expose] def Extends (q p : PartialAssignment V) : Prop :=
  ∃ h : p.domain ⊆ q.domain, q.restrict p.domain h = p

/-- Filling outside the domain leaves the restricted values unchanged. -/
theorem fill_restrict_of_mem [DecidableEq V] (p : PartialAssignment V) (U : Finset V)
    (hU : U ⊆ p.domain) {v : V} (hv : v ∈ U) :
    (p.restrict U hU).fill v = p.fill v := by
  simp [restrict, fill, hv, hU hv]

/-- A larger partial assignment agrees on every variable of the original domain. -/
theorem fill_eq_of_extends [DecidableEq V] {p q : PartialAssignment V}
    (h : q.Extends p) {v : V} (hv : v ∈ p.domain) : q.fill v = p.fill v := by
  obtain ⟨hsub, heq⟩ := h
  rw [← fill_restrict_of_mem q p.domain hsub hv, heq]

end PartialAssignment

/-- Definition 2.7. A nonempty, restriction-closed set of partial assignments with the
specified extension property. -/
structure LocalStrategy {V : Type} [DecidableEq V] (I : Instance V) (k ℓ : ℕ) where
  /-- The family of available partial assignments. -/
  family : Set (PartialAssignment V)
  /-- The family is nonempty. -/
  nonempty : family.Nonempty
  /-- Members satisfy all the constraints induced on their domains. -/
  localSatisfaction : ∀ p ∈ family, p.LocallySatisfying I
  /-- Members are defined on at most ℓ variables. -/
  domainBound : ∀ p ∈ family, p.domain.card ≤ ℓ
  /-- Restricting to any smaller domain preserves membership. -/
  closedUnderRestriction : ∀ p ∈ family, ∀ U (hU : U ⊆ p.domain), p.restrict U hU ∈ family
  /-- Members on at most k variables extend to any containing domain of size at most ℓ. -/
  extensions : ∀ p ∈ family, p.domain.card ≤ k →
    ∀ U : Finset V, p.domain ⊆ U → U.card ≤ ℓ →
      ∃ q ∈ family, q.domain = U ∧ q.Extends p

/-- Definition 2.8. Any instance admitting a strategy with these parameters is satisfiable. -/
@[expose] def Language.HasWidth (Γ : Language) (k ℓ : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ ℓ ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] (I : Instance V), I.Over Γ →
      Nonempty (LocalStrategy I k ℓ) → I.Satisfiable

/-- Definition 2.8. Both width parameters can be chosen uniformly for the language. -/
@[expose] def Language.BoundedWidth (Γ : Language) : Prop :=
  ∃ k ℓ : ℕ, Γ.HasWidth k ℓ

/-- A strategy has a member on every domain within its domain-size limit. -/
theorem LocalStrategy.exists_on {V : Type} [DecidableEq V] {I : Instance V} {k ℓ : ℕ}
    (H : LocalStrategy I k ℓ) (U : Finset V) (hU : U.card ≤ ℓ) :
    ∃ p ∈ H.family, p.domain = U := by
  obtain ⟨p, hp⟩ := H.nonempty
  have hsub : ∅ ⊆ p.domain := Finset.empty_subset _
  have hmem := H.closedUnderRestriction p hp ∅ hsub
  obtain ⟨q, hq, hdomain, _⟩ :=
    H.extensions (p.restrict ∅ hsub) hmem (by simp [PartialAssignment.restrict])
      U (Finset.empty_subset _) hU
  exact ⟨q, hq, hdomain⟩

/-- Finite duality implies bounded width, by extending the empty partial assignment to
an alleged bounded witness of unsatisfiability. -/
theorem Language.boundedWidth_of_finiteDuality {Γ : Language} (h : Γ.FiniteDuality) :
    Γ.BoundedWidth := by
  obtain ⟨d, hd⟩ := h
  refine ⟨1, max 1 d, le_rfl, le_max_left _ _, ?_⟩
  intro V _ _ I hI hH
  by_contra hunsat
  obtain ⟨U, hcard, hbad⟩ := hd I hI hunsat
  obtain ⟨H⟩ := hH
  obtain ⟨p, hp, hpU⟩ := H.exists_on U (hcard.trans (le_max_right _ _))
  exact hbad ⟨p.fill, hpU ▸ H.localSatisfaction p hp⟩

end

end Papers.arxiv_2609_32357
