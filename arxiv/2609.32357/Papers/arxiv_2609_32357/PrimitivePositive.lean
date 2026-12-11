/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.CSP
public import PaperLib.ModelTheory.UniversalAlgebra.PolymorphismClone
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.EquivFin

/-!
# Primitive-positive definitions and equality elimination

Definition 2.10 and Lemma 2.12 of arXiv:2609.32357v1.
-/

namespace Papers.arxiv_2609_32357

public section

open PaperLib.UniversalAlgebra

namespace Language

/-- View the Boolean constraint language as a relational first-order signature. -/
@[expose] def ppSignature (Γ : Language) : FirstOrder.Language where
  Functions _ := Empty
  Relations k := {R : BooleanRelation // R ∈ Γ ∧ R.arity = k}

/-- Interpret relation symbols by the tuples of the corresponding Boolean relation. -/
instance ppStructure (Γ : Language) : Γ.ppSignature.Structure Bool where
  funMap f := Empty.elim f
  RelMap R x := (fun i ↦ x (Fin.cast R.property.2 i)) ∈ R.val.tuples

/-- A pp formula without any falsehood atoms defines this relation over Γ. -/
@[expose] def PPDefines (Γ : Language) (R : BooleanRelation) : Prop :=
  ∃ φ : PPFormula Γ.ppSignature (Fin R.arity),
    (∀ a ∈ φ.atoms, a ≠ .falsum) ∧
      ∀ x, φ.Realize Bool x ↔ x ∈ R.tuples

/-- An equality-free pp definition uses only relation application atoms. -/
@[expose] def EqualityFreePPDefines (Γ : Language) (R : BooleanRelation) : Prop :=
  ∃ φ : PPFormula Γ.ppSignature (Fin R.arity),
    (∀ a ∈ φ.atoms, ∃ (k : ℕ) (r : Γ.ppSignature.Relations k) (xs : Fin k → _),
      a = .rel r xs) ∧
      ∀ x, φ.Realize Bool x ↔ x ∈ R.tuples

/-- An equality-free pp definition with at most the given numbers of atoms and witnesses. -/
@[expose] def BoundedEqualityFreePPDefines (Γ : Language) (R : BooleanRelation)
    (atoms witnesses : ℕ) : Prop :=
  ∃ φ : PPFormula Γ.ppSignature (Fin R.arity),
    φ.atoms.length ≤ atoms ∧ φ.numQuant ≤ witnesses ∧
    (∀ a ∈ φ.atoms, ∃ (k : ℕ) (r : Γ.ppSignature.Relations k) (xs : Fin k → _),
      a = .rel r xs) ∧
      ∀ x, φ.Realize Bool x ↔ x ∈ R.tuples

end Language

namespace BooleanRelation

/-- Distinct coordinates can be assigned different values in a tuple of the relation. -/
@[expose] def Irredundant (R : BooleanRelation) : Prop :=
  ∀ i j : Fin R.arity, i ≠ j → ∃ x ∈ R.tuples, x i ≠ x j

end BooleanRelation

private def retainRelationAtom {L : FirstOrder.Language} {V W : Type}
    (f : V → W) : PPAtom L V → Option (PPAtom L W)
  | .rel R xs => some (.rel R (f ∘ xs))
  | .falsum | .varEq _ _ => none

/-- Lemma 2.12. A pp definition of an irredundant relation can eliminate its equality atoms. -/
theorem equalityFreePPDefines_of_irredundant {Γ : Language} {R : BooleanRelation}
    (hR : R.Irredundant) (h : Γ.PPDefines R) : Γ.EqualityFreePPDefines R := by
  classical
  obtain ⟨φ, hnoFalse, hφ⟩ := h
  let V := Fin R.arity ⊕ Fin φ.numQuant
  let r : V → V → Prop := fun u v ↦ PPAtom.varEq u v ∈ φ.atoms
  let Q := Quot r
  let q : V → Q := Quot.mk r
  let : Finite Q := Finite.of_surjective q (fun w ↦ Quot.inductionOn w fun a ↦ ⟨a, rfl⟩)
  let : Fintype Q := Fintype.ofFinite Q
  let equiv : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  have liftAssignment (x : Fin R.arity → Bool) (y : Fin φ.numQuant → Bool)
      (hxy : ∀ a ∈ φ.atoms, a.Realize Bool (Sum.elim x y)) :
      ∃ f : Q → Bool, ∀ v, f (q v) = Sum.elim x y v := by
    refine ⟨Quot.lift (Sum.elim x y) (fun u v huv ↦ hxy (.varEq u v) huv), ?_⟩
    intro v
    rfl
  have freeInjective : Function.Injective (fun i : Fin R.arity ↦ q (.inl i)) := by
    intro i j hij
    by_contra hne
    obtain ⟨x, hx, hd⟩ := hR i j hne
    obtain ⟨y, hy⟩ := (hφ x).mpr hx
    obtain ⟨f, hf⟩ := liftAssignment x y hy
    apply hd
    exact (hf (.inl i)).symm.trans ((congrArg f hij).trans (hf (.inl j)))
  let label (w : Q) : Fin R.arity ⊕ Fin (Fintype.card Q) :=
    if h : ∃ i, q (.inl i) = w then .inl h.choose else .inr (equiv w)
  have label_free (i : Fin R.arity) : label (q (.inl i)) = .inl i := by
    let h : ∃ j, q (.inl j) = q (.inl i) := ⟨i, rfl⟩
    suffices h.choose = i by simp [label, h, this]
    exact freeInjective h.choose_spec
  let ψ : PPFormula Γ.ppSignature (Fin R.arity) :=
    ⟨Fintype.card Q, φ.atoms.filterMap (retainRelationAtom (label ∘ q))⟩
  refine ⟨ψ, ?_, ?_⟩
  · intro a ha
    obtain ⟨b, _, hb⟩ := List.mem_filterMap.mp ha
    cases b with
    | falsum => cases hb
    | varEq _ _ => cases hb
    | rel t xs =>
      injection hb with hEq
      exact ⟨_, t, _, hEq.symm⟩
  · intro x
    rw [← hφ]
    constructor
    · rintro ⟨z, hz⟩
      let y := fun i : Fin φ.numQuant ↦ Sum.elim x z (label (q (.inr i)))
      have hp (u : V) : Sum.elim x y u = Sum.elim x z ((label ∘ q) u) := by
        cases u with
        | inl i => simp [label_free]
        | inr i => rfl
      refine ⟨y, fun a ha ↦ ?_⟩
      cases a with
      | falsum => exact False.elim (hnoFalse _ ha rfl)
      | varEq u v =>
        change Sum.elim x y u = Sum.elim x y v
        have hq : q u = q v := Quot.sound ha
        rw [hp, hp]
        exact congrArg (fun w ↦ Sum.elim x z (label w)) hq
      | rel t xs =>
        have hmem : (PPAtom.rel t xs).relabel (label ∘ q) ∈ ψ.atoms :=
          List.mem_filterMap.mpr ⟨.rel t xs, ha, rfl⟩
        have hz' := (PPAtom.realize_relabel (label ∘ q) (.rel t xs) (Sum.elim x z)).1
          (hz _ hmem)
        have heq : Sum.elim x y = Sum.elim x z ∘ (label ∘ q) := funext hp
        rw [heq]
        exact hz'
    · rintro ⟨y, hy⟩
      obtain ⟨f, hf⟩ := liftAssignment x y hy
      let z := fun j ↦ f (equiv.symm j)
      have hp (v : V) : Sum.elim x z ((label ∘ q) v) = Sum.elim x y v := by
        change Sum.elim x z (label (q v)) = _
        by_cases hv : ∃ i, q (.inl i) = q v
        · calc
            Sum.elim x z (label (q v)) = x hv.choose := by simp [label, hv]
            _ = f (q (.inl hv.choose)) := (hf (.inl hv.choose)).symm
            _ = f (q v) := congrArg f hv.choose_spec
            _ = _ := hf v
        · simpa [label, hv, z] using hf v
      refine ⟨z, fun a ha ↦ ?_⟩
      obtain ⟨b, hb, hab⟩ := List.mem_filterMap.mp ha
      cases b with
      | falsum => cases hab
      | varEq _ _ => cases hab
      | rel t xs =>
        have heq : Sum.elim x z ∘ (label ∘ q) = Sum.elim x y := funext hp
        have hae : a = (PPAtom.rel t xs).relabel (label ∘ q) :=
          (Option.some.inj hab).symm
        rw [hae, PPAtom.realize_relabel, heq]
        exact hy _ hb

private def toConstraint {Γ : Language} {V : Type} :
    PPAtom Γ.ppSignature V → Option (Constraint V)
  | .rel R xs => some ⟨R.val, xs ∘ Fin.cast R.property.2⟩
  | .falsum | .varEq _ _ => none

private theorem replacement_constraints_of_formula {Γ : Language} {R : BooleanRelation}
    (φ : PPFormula Γ.ppSignature (Fin R.arity))
    (hatoms : ∀ a ∈ φ.atoms, ∃ (k : ℕ) (r : Γ.ppSignature.Relations k) (xs : Fin k → _),
      a = .rel r xs)
    (hφ : ∀ x, φ.Realize Bool x ↔ x ∈ R.tuples) :
    ∃ I : Instance (Fin R.arity ⊕ Fin φ.numQuant), I.card ≤ φ.atoms.length ∧ I.Over Γ ∧
      ∀ x, (∃ y, I.IsSolution (Sum.elim x y)) ↔ x ∈ R.tuples := by
  let I : Instance (Fin R.arity ⊕ Fin φ.numQuant) :=
    (φ.atoms.filterMap toConstraint : Multiset (Constraint _))
  refine ⟨I, ?_, ?_, ?_⟩
  · simpa only [I, Multiset.coe_card] using List.length_filterMap_le ..
  · intro c hc
    obtain ⟨a, ha, heq⟩ := List.mem_filterMap.mp (Multiset.mem_coe.mp hc)
    obtain ⟨_, r, xs, rfl⟩ := hatoms a ha
    obtain rfl := Option.some.inj heq
    exact r.property.1
  · intro x
    rw [← hφ]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y, fun a ha ↦ ?_⟩
      obtain ⟨_, r, xs, rfl⟩ := hatoms a ha
      let c : Constraint (Fin R.arity ⊕ Fin φ.numQuant) :=
        ⟨r.val, xs ∘ Fin.cast r.property.2⟩
      have hc : c ∈ I := Multiset.mem_coe.mpr (List.mem_filterMap.mpr ⟨.rel r xs, ha, rfl⟩)
      exact hy c hc
    · rintro ⟨y, hy⟩
      refine ⟨y, fun c hc ↦ ?_⟩
      obtain ⟨a, ha, heq⟩ := List.mem_filterMap.mp (Multiset.mem_coe.mp hc)
      obtain ⟨_, r, xs, rfl⟩ := hatoms a ha
      obtain rfl := Option.some.inj heq
      exact hy _ ha

/-- The atoms of an equality-free pp definition form a multiset of replacement constraints.
An assignment to the original relation extends to a solution exactly when it belongs to
that relation. The variables for the witnesses are disjoint from the free variables. -/
theorem replacement_constraints_of_equalityFreePPDefines {Γ : Language} {R : BooleanRelation}
    (h : Γ.EqualityFreePPDefines R) :
    ∃ (n : ℕ) (I : Instance (Fin R.arity ⊕ Fin n)), I.Over Γ ∧
      ∀ x, (∃ y, I.IsSolution (Sum.elim x y)) ↔ x ∈ R.tuples := by
  obtain ⟨φ, hatoms, hφ⟩ := h
  obtain ⟨I, _, hI, hrealize⟩ := replacement_constraints_of_formula φ hatoms hφ
  exact ⟨φ.numQuant, I, hI, hrealize⟩

/-- Bounded replacement retains the atomic-formula and witness counts of the pp definition. -/
theorem replacement_constraints_of_boundedEqualityFreePPDefines {Γ : Language}
    {R : BooleanRelation} {a b : ℕ} (h : Γ.BoundedEqualityFreePPDefines R a b) :
    ∃ (n : ℕ) (I : Instance (Fin R.arity ⊕ Fin n)), n ≤ b ∧ I.card ≤ a ∧ I.Over Γ ∧
      ∀ x, (∃ y, I.IsSolution (Sum.elim x y)) ↔ x ∈ R.tuples := by
  obtain ⟨φ, ha, hb, hatoms, hφ⟩ := h
  obtain ⟨I, hcard, hI, hrealize⟩ := replacement_constraints_of_formula φ hatoms hφ
  exact ⟨φ.numQuant, I, hb, hcard.trans ha, hI, hrealize⟩

/-- A fixed finite family of equality-free pp formulas admits uniform bounds on its sizes. -/
theorem exists_boundedEqualityFreePPDefines {Γ Λ : Language}
    (h : ∀ R ∈ Λ, Γ.EqualityFreePPDefines R) :
    ∃ a b : ℕ, 1 ≤ a ∧ ∀ R ∈ Λ, Γ.BoundedEqualityFreePPDefines R a b := by
  classical
  let φ (R : Λ) := (h R.val R.property).choose
  let a := Λ.attach.sup (fun R => (φ R).atoms.length)
  let b := Λ.attach.sup (fun R => (φ R).numQuant)
  refine ⟨max 1 a, b, le_max_left _ _, fun R hR => ?_⟩
  let q : Λ := ⟨R, hR⟩
  exact ⟨φ q,
    (Finset.le_sup (f := fun R => (φ R).atoms.length) (Finset.mem_attach Λ q)).trans
      (le_max_right _ _),
    Finset.le_sup (f := fun R => (φ R).numQuant) (Finset.mem_attach Λ q),
    (h R hR).choose_spec⟩

end

end Papers.arxiv_2609_32357
