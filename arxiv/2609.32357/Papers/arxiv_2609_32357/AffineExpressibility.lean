/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.BooleanClones
public import Papers.arxiv_2609_32357.RelationClasses
public import Papers.arxiv_2609_32357.ExactUpper
public import Papers.arxiv_2609_32357.PrimitivePositive
public import Papers.arxiv_2609_32357.Parity
import Mathlib.Tactic

/-!
# Affine expressibility outside bounded width

Proposition 2.11 of arXiv:2609.32357v1. The coordinate operations that would
witness a bounded-width class are absent, so each polymorphism preserves
self-dual affine relations. Finite-domain Pol–Inv yields pp definitions.
-/

namespace Papers.arxiv_2609_32357

public section

open PaperLib PaperLib.Computability.SchaeferHolantKernel
open PaperLib.UniversalAlgebra PaperLib.Data.Bool BooleanFunction

/-- The five relational classes in the Boolean bounded-width criterion. -/
@[expose] def Language.WidthClass (Γ : Language) : Prop :=
  Γ.ValidAt false ∨ Γ.ValidAt true ∨ Γ.HornAt true ∨ Γ.HornAt false ∨ Γ.Bijunctive

/-- Every language in one of the five classes has bounded width. -/
theorem Language.boundedWidth_of_widthClass {Γ : Language} (hΓ : Γ.WidthClass) :
    Γ.BoundedWidth := by
  rcases hΓ with h | h | h | h | h
  · exact Language.boundedWidth_of_finiteDuality (Language.finiteDuality_of_structural (Or.inl h))
  · exact Language.boundedWidth_of_finiteDuality
      (Language.finiteDuality_of_structural (Or.inr (Or.inl h)))
  · exact Language.boundedWidth_of_hornAt h
  · exact Language.boundedWidth_of_hornAt h
  · exact Language.boundedWidth_of_bijunctive h

/-- The relation family obtained by grouping the constraint relations by arity. -/
@[expose] def Language.relationFamily (Γ : Language) (r : ℕ) : Set (Set (Fin r → Bool)) :=
  Set.range fun R : Γ.ppSignature.Relations r => {a | FirstOrder.Language.Structure.RelMap R a}

private theorem map_mem_of_mem_polymorphismClone {Γ : Language} {n : ℕ}
    {f : (Fin n → Bool) → Bool} (hf : f ∈ (polymorphismClone Γ.relationFamily).ops n)
    {R : BooleanRelation} (hR : R ∈ Γ) (M : Fin n → Fin R.arity → Bool)
    (hM : ∀ i, M i ∈ R.tuples) :
    (fun j => f (fun i => M i j)) ∈ R.tuples := by
  have hmem : (R.tuples : Set (Fin R.arity → Bool)) ∈ Γ.relationFamily R.arity := by
    refine ⟨⟨R, hR, rfl⟩, ?_⟩
    ext a
    rfl
  have hp := (mem_polymorphismClone_ops_iff.mp hf).2 _ _ hmem
  exact isPolymorphismOf_iff.mp hp M hM

private theorem validAt_of_constFalse {Γ : Language} (hΓ : Γ.WellFormed)
    (h : constFalseOp ∈ (polymorphismClone Γ.relationFamily).ops 1) : Γ.ValidAt false := by
  intro R hR
  obtain ⟨x, hx⟩ := (hΓ.2 R hR).2
  simpa only [constFalseOp_def] using
    map_mem_of_mem_polymorphismClone h hR (fun _ => x) (fun _ => hx)

private theorem validAt_of_constTrue {Γ : Language} (hΓ : Γ.WellFormed)
    (h : constTrueOp ∈ (polymorphismClone Γ.relationFamily).ops 1) : Γ.ValidAt true := by
  intro R hR
  obtain ⟨x, hx⟩ := (hΓ.2 R hR).2
  simpa only [constTrueOp_def] using
    map_mem_of_mem_polymorphismClone h hR (fun _ => x) (fun _ => hx)

private theorem hornAt_of_andOp {Γ : Language}
    (h : andOp ∈ (polymorphismClone Γ.relationFamily).ops 2) : Γ.HornAt true := by
  intro R hR
  apply BooleanRelation.hornAt_of_meetAt
  intro x hx y hy
  have hinputs (i : Fin 2) : (![x, y] i) ∈ R.tuples := by
    fin_cases i
    · exact hx
    · exact hy
  convert map_mem_of_mem_polymorphismClone h hR ![x, y] hinputs using 1
  ext j
  cases h₁ : x j <;> cases h₂ : y j <;> simp [meetAt, andOp_def, h₁, h₂]

private theorem hornAt_of_orOp {Γ : Language}
    (h : orOp ∈ (polymorphismClone Γ.relationFamily).ops 2) : Γ.HornAt false := by
  intro R hR
  apply BooleanRelation.hornAt_of_meetAt
  intro x hx y hy
  have hinputs (i : Fin 2) : (![x, y] i) ∈ R.tuples := by
    fin_cases i
    · exact hx
    · exact hy
  convert map_mem_of_mem_polymorphismClone h hR ![x, y] hinputs using 1
  ext j
  cases h₁ : x j <;> cases h₂ : y j <;> simp [meetAt, orOp_def, h₁, h₂]

private theorem bijunctive_of_majOp {Γ : Language} (hΓ : Γ.WellFormed)
    (h : majOp ∈ (polymorphismClone Γ.relationFamily).ops 3) : Γ.Bijunctive := by
  intro R hR
  apply BooleanRelation.bijunctive_of_majority (hΓ.2 R hR).2
  rw [closedUnderMajority_iff]
  intro x hx y hy z hz
  change (fun i => TwoSAT.boolMedian (x i) (y i) (z i)) ∈ R.tuples
  have hinputs (i : Fin 3) : (![x, y, z] i) ∈ R.tuples := by
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  convert map_mem_of_mem_polymorphismClone h hR ![x, y, z] hinputs using 1
  ext j
  cases h₁ : x j <;> cases h₂ : y j <;> cases h₃ : z j <;>
    simp [majOp_def, TwoSAT.boolMedian, h₁, h₂, h₃]

/-- Convert a finite-domain Pol–Inv witness into a pp formula over the paper's signature. -/
theorem Language.ppDefines_of_invariant {Γ : Language} {R : BooleanRelation}
    (hne : R.tuples.Nonempty)
    (h : (R.tuples : Set (Fin R.arity → Bool)) ∈
      invariantRelations (polymorphismClone Γ.relationFamily) R.arity) :
    Γ.PPDefines R := by
  classical
  obtain ⟨m, p, q, lhs, rhs, ar, rel, hrel, args, hdef⟩ :=
    (isPPDefinable_iff.mp ((mem_invariantRelations_polymorphismClone_iff
      (R := (R.tuples : Set (Fin R.arity → Bool))) (by exact hne)).mp h))
  choose sym hsym using hrel
  let eqAtoms : List (PPAtom Γ.ppSignature (Fin R.arity ⊕ Fin m)) :=
    List.ofFn fun i : Fin q => .varEq (lhs i) (rhs i)
  let relAtoms : List (PPAtom Γ.ppSignature (Fin R.arity ⊕ Fin m)) :=
    List.ofFn fun j : Fin p => .rel (sym j) (args j)
  refine ⟨⟨m, eqAtoms ++ relAtoms⟩, ?_, ?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      simp
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      simp
  · intro x
    rw [show x ∈ R.tuples ↔ x ∈ (R.tuples : Set (Fin R.arity → Bool)) from Iff.rfl, hdef]
    apply exists_congr
    intro y
    constructor
    · intro h
      refine ⟨fun i => ?_, fun j => ?_⟩
      · exact h _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
      · rw [← hsym j]
        exact h _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩))
    · rintro ⟨heq, hrel⟩ a ha
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
        exact heq i
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
        have hreal := hrel j
        rw [← hsym j] at hreal
        exact hreal

/-- Every nonempty self-dual affine relation has a pp definition over a well-formed language
outside the five classes in the Boolean bounded-width criterion. -/
theorem Language.ppDefines_selfDual_affine_of_not_widthClass {Γ : Language}
    (hΓ : Γ.WellFormed) (hwidth : ¬ Γ.WidthClass)
    {R : BooleanRelation} (hne : R.tuples.Nonempty) (hsd : R.SelfDual) (haff : R.Affine) :
    Γ.PPDefines R := by
  apply Language.ppDefines_of_invariant hne
  apply clone_preserves_selfDual_affine
  · exact fun h => hwidth (Or.inl (validAt_of_constFalse hΓ h))
  · exact fun h => hwidth (Or.inr (Or.inl (validAt_of_constTrue hΓ h)))
  · exact fun h => hwidth (Or.inr (Or.inr (Or.inl (hornAt_of_andOp h))))
  · exact fun h => hwidth (Or.inr (Or.inr (Or.inr (Or.inl (hornAt_of_orOp h)))))
  · exact fun h => hwidth (Or.inr (Or.inr (Or.inr (Or.inr (bijunctive_of_majOp hΓ h)))))
  · exact (closedUnderAffineXor_iff _).mp (R.affine_iff_closedUnderAffineXor.mp haff)
  · exact fun x hx => (hsd x).mp hx

/-- Proposition 2.11: nonempty self-dual affine relations are expressible without
constants outside bounded width. -/
theorem Language.ppDefines_selfDual_affine {Γ : Language}
    (hΓ : Γ.WellFormed) (hwidth : ¬ Γ.BoundedWidth)
    {R : BooleanRelation} (hne : R.tuples.Nonempty) (hsd : R.SelfDual) (haff : R.Affine) :
    Γ.PPDefines R :=
  Language.ppDefines_selfDual_affine_of_not_widthClass hΓ
    (fun h => hwidth (Language.boundedWidth_of_widthClass h)) hne hsd haff

/-- Each of the two four-variable parity relations is nonempty. -/
theorem parityRelation_nonempty (b : Bool) : (parityRelation b).tuples.Nonempty := by
  refine ⟨![b, false, false, false], (mem_parityRelation b _).mpr ?_⟩
  cases b <;> rfl

/-- Four-variable parity is closed under complement because the arity is even. -/
theorem parityRelation_isSelfDual (b : Bool) : (parityRelation b).SelfDual := by
  change ∀ x : Fin 4 → Bool, x ∈ (parityRelation b).tuples ↔
    (fun i => !(x i)) ∈ (parityRelation b).tuples
  intro x
  exact ⟨parityRelation_selfDual b x, fun h => by
    simpa only [Bool.not_not] using parityRelation_selfDual b (fun i => !(x i)) h⟩

/-- A parity relation has one affine equation with every coefficient equal to one. -/
theorem parityRelation_affine (b : Bool) : (parityRelation b).Affine := by
  refine ⟨[⟨fun _ => true, b⟩], ?_⟩
  change ∀ x : Fin 4 → Bool, x ∈ (parityRelation b).tuples ↔
    AffineBoolSystem.Satisfies [⟨fun _ => true, b⟩] x
  intro x
  rw [mem_parityRelation, AffineBoolSystem.satisfies_cons,
    and_iff_left (AffineBoolSystem.satisfies_nil x), AffineBoolEq.satisfies_iff]
  have h : ∀ (x : Fin 4 → Bool) (b : Bool), parity4 (x 0) (x 1) (x 2) (x 3) = b ↔
      (((Finset.univ.filter fun i => x i).card % 2 = 1) ↔ b = true) := by
    decide
  simpa only [Bool.true_and] using h x b

/-- The two parity relations admit equality-free pp definitions outside the five classes. -/
theorem Language.parity_equalityFreePPDefines_of_not_widthClass {Γ : Language}
    (hΓ : Γ.WellFormed) (hwidth : ¬ Γ.WidthClass) (b : Bool) :
    Γ.EqualityFreePPDefines (parityRelation b) := by
  apply equalityFreePPDefines_of_irredundant (R := parityRelation b)
    (parityRelation_irredundant b)
  exact Language.ppDefines_selfDual_affine_of_not_widthClass hΓ hwidth
    (parityRelation_nonempty b) (parityRelation_isSelfDual b) (parityRelation_affine b)

end

end Papers.arxiv_2609_32357
