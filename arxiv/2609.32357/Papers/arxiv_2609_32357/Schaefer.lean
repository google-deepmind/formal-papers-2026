/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.AffineExpressibility
public import CslibFrontier.Computability.Complexity.Problems.CSP.Schaefer
import CslibFrontier.Logics.Propositional.CNF.Majority
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto

/-! # Schaefer's dichotomy for the paper's Boolean languages

The fixed alphabet consists of the members of the given finite language. Reading a truth-table
symbol at its declared arity recovers the paper's tuple semantics. We apply the certified
Schaefer dichotomy for the native binary encoding after identifying its six polymorphism
cases with the paper's syntactic relation classes.
-/

namespace Papers.arxiv_2609_32357

public section

open Cslib.Logic.PL Cslib.Logic
open Cslib.Complexity Turing.MultiTapeTM PaperLib.Data.Bool

/-- A language is affine if all of its relations have affine presentations. -/
@[expose] def Language.Affine (Γ : Language) : Prop := ∀ R ∈ Γ, R.Affine

/-- The six relational tractability classes in Schaefer's dichotomy. -/
@[expose] def Language.SchaeferClass (Γ : Language) : Prop := Γ.WidthClass ∨ Γ.Affine

/-- Arity of each symbol in the fixed alphabet of a language. -/
abbrev Language.symbolArity {Γ : Language} (R : Γ) : ℕ := R.val.arity

/-- Executable list semantics for a fixed truth table, rejecting all incorrect lengths. -/
@[expose] def Language.symbolSemantics {Γ : Language} (R : Γ) (bits : List Bool) : Bool :=
  decide (∃ a ∈ R.val.tuples, List.ofFn a = bits)

/-- On fixed-length tuples, the encoded semantics reads the original truth table. -/
theorem Language.symbolSemantics_ofFn {Γ : Language} (R : Γ) (a : Fin R.val.arity → Bool) :
    Language.symbolSemantics R (List.ofFn a) = true ↔ a ∈ R.val.tuples := by
  simp [Language.symbolSemantics, List.ofFn_inj]

private theorem nativeRelation_eq {Γ : Language} (R : Γ) :
    CSP.booleanRelation Language.symbolArity Language.symbolSemantics R =
      (R.val.tuples : Set (Fin R.val.arity → Bool)) := by
  ext a
  exact Language.symbolSemantics_ofFn R a

private theorem hasPolymorphism_iff {Γ : Language} {J : Type} (f : (J → Bool) → Bool) :
    CSP.HasPolymorphism (Rel := Γ) Language.symbolArity Language.symbolSemantics f ↔
      ∀ R ∈ Γ, IsPolymorphism f (R.tuples : Set (Fin R.arity → Bool)) := by
  simp_rw [CSP.HasPolymorphism, nativeRelation_eq]
  exact Subtype.forall

private theorem validAt_iff_const {Γ : Language} (hΓ : Γ.WellFormed) (b : Bool) :
    CSP.HasPolymorphism (Rel := Γ) Language.symbolArity Language.symbolSemantics
      (fun _ : Fin 1 → Bool => b) ↔ Γ.ValidAt b := by
  rw [CSP.hasPolymorphism_const_iff]
  simp_rw [nativeRelation_eq, Finset.mem_coe]
  constructor
  · intro h R hR
    exact h ⟨R, hR⟩ (hΓ.2 R hR).2
  · intro h R _
    exact h R R.property

private theorem meetAt_eq {V : Type} (b : Bool) (x y : V → Bool) :
    meetAt b x y = fun i => if b then x i && y i else x i || y i := by
  funext i
  cases b <;> cases hx : x i <;> cases hy : y i <;> simp [meetAt, hx, hy]

private theorem hornAt_iff_binary {Γ : Language} (b : Bool) :
    CSP.HasPolymorphism (Rel := Γ) Language.symbolArity Language.symbolSemantics
      (fun a : Fin 2 → Bool => if b then a 0 && a 1 else a 0 || a 1) ↔ Γ.HornAt b := by
  rw [hasPolymorphism_iff]
  constructor
  · intro h R hR
    apply BooleanRelation.hornAt_of_meetAt b
    intro x hx y hy
    rw [meetAt_eq]
    have hxy : ∀ i : Fin 2, ![x, y] i ∈ R.tuples := by
      intro i
      fin_cases i <;> assumption
    exact h R hR ![x, y] hxy
  · intro h R hR a ha
    rw [← meetAt_eq]
    exact BooleanRelation.meetAt_mem (h R hR) (ha 0) (ha 1)

private theorem ternary_iff {n : ℕ} (S : Set (Fin n → Bool)) (f : (Fin 3 → Bool) → Bool)
    (g : Bool → Bool → Bool → Bool) (hfg : ∀ a, f a = g (a 0) (a 1) (a 2)) :
    IsPolymorphism f S ↔
      ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, (fun i => g (x i) (y i) (z i)) ∈ S := by
  constructor
  · intro h x hx y hy z hz
    have hxyz : ∀ i : Fin 3, ![x, y, z] i ∈ S := by
      intro i
      fin_cases i <;> assumption
    exact (funext (fun i => hfg (fun j => ![x, y, z] j i))) ▸ h ![x, y, z] hxyz
  · intro h a ha
    exact (funext (fun i => hfg (fun j => a j i))).symm ▸
      h (a 0) (ha 0) (a 1) (ha 1) (a 2) (ha 2)

private theorem ternary_tables :
    (∀ a : Fin 3 → Bool, Cslib.majority 3 a = TwoSAT.boolMedian (a 0) (a 1) (a 2)) ∧
      (∀ a : Fin 3 → Bool, Cslib.parity 3 a = boolAffine (a 0) (a 1) (a 2)) := by
  decide

private theorem bijunctive_majority {R : BooleanRelation} (hR : R.Bijunctive) :
    IsPolymorphism (Cslib.majority 3) (R.tuples : Set (Fin R.arity → Bool)) := by
  rw [Cslib.Logic.PL.isPolymorphism_majority_iff]
  intro x hx y hy z hz
  obtain ⟨F, hF, hdef⟩ := hR
  apply (hdef _).mpr
  intro C hC
  let D : Cslib.Logic.PL.Clause (Fin R.arity) := C.toList.map fun l => (l.var, l.polarity)
  have heval (a : Fin R.arity → Bool) :
      D.eval a = true ↔ BooleanFunction.evalClause C a = true := by
    simp [D, Cslib.Logic.PL.Clause.eval_eq_true_iff, BooleanFunction.evalClause_eq_true_iff,
      BooleanFunction.Literal.eval_eq_true_iff]
  have hD : D.length ≤ 2 := by simpa [D] using hF C hC
  exact (heval _).mp (Cslib.Logic.PL.Clause.eval_median_of_length_le_two hD
    ((heval x).mpr ((hdef x).mp hx C hC))
    ((heval y).mpr ((hdef y).mp hy C hC))
    ((heval z).mpr ((hdef z).mp hz C hC)))

private theorem bijunctive_iff_majority {Γ : Language} (hΓ : Γ.WellFormed) :
    CSP.HasPolymorphism (Rel := Γ) Language.symbolArity Language.symbolSemantics
      (Cslib.majority 3) ↔
      Γ.Bijunctive := by
  rw [hasPolymorphism_iff]
  constructor
  · intro h R hR
    apply BooleanRelation.bijunctive_of_majority (hΓ.2 R hR).2
    rw [closedUnderMajority_iff]
    exact (ternary_iff _ _ _ ternary_tables.1).mp (h R hR)
  · exact fun h R hR => bijunctive_majority (h R hR)

private theorem affine_iff_parity {Γ : Language} :
    CSP.HasPolymorphism (Rel := Γ) Language.symbolArity Language.symbolSemantics
      (Cslib.parity 3) ↔
      Γ.Affine := by
  rw [hasPolymorphism_iff]
  unfold Language.Affine
  refine forall_congr' fun R => imp_congr_right fun _ => ?_
  rw [BooleanRelation.affine_iff_closedUnderAffineXor, closedUnderAffineXor_iff]
  exact ternary_iff _ _ _ ternary_tables.2

/-- For the paper's nonempty truth tables, the syntactic Schaefer classes are precisely the
six common-polymorphism cases of the same constraint language. -/
theorem Language.hasSchaeferPolymorphism_iff {Γ : Language} (hΓ : Γ.WellFormed) :
    CSP.HasSchaeferPolymorphism (Rel := Γ) Language.symbolArity Language.symbolSemantics ↔
      Γ.SchaeferClass := by
  rw [CSP.HasSchaeferPolymorphism, validAt_iff_const hΓ, validAt_iff_const hΓ,
    show CSP.HasPolymorphism (Rel := Γ) Language.symbolArity Language.symbolSemantics
        (fun a : Fin 2 → Bool => a 0 && a 1) ↔ Γ.HornAt true from hornAt_iff_binary true,
    show CSP.HasPolymorphism (Rel := Γ) Language.symbolArity Language.symbolSemantics
        (fun a : Fin 2 → Bool => a 0 || a 1) ↔ Γ.HornAt false from hornAt_iff_binary false,
    bijunctive_iff_majority hΓ, affine_iff_parity]
  unfold Language.SchaeferClass Language.WidthClass
  tauto

/-- The decision problem over a fixed language, with natural-numbered variables and a guard
that scope lengths match their relation symbols. -/
abbrev Language.satProblem (Γ : Language) : Set (CSP Γ ℕ) :=
  CSPSAT Language.symbolArity Language.symbolSemantics

private def readConstraint {Γ : Language} {V : Type}
    (c : Cslib.Logic.PL.Constraint Γ V) (h : c.scope.length = Language.symbolArity c.rel) :
    Constraint V :=
  ⟨c.rel, fun i => c.scope.get (Fin.cast h.symm i)⟩

private theorem readConstraint_scope {Γ : Language} {V : Type}
    (c : Cslib.Logic.PL.Constraint Γ V) (h : c.scope.length = Language.symbolArity c.rel) :
    List.ofFn (readConstraint c h).scope = c.scope := by
  apply List.ext_getElem
  · simpa [readConstraint] using h.symm
  · intro i hi₁ hi₂
    simp [readConstraint]

private theorem readConstraint_satisfies {Γ : Language} {V : Type}
    (c : Cslib.Logic.PL.Constraint Γ V) (h : c.scope.length = Language.symbolArity c.rel)
    (x : V → Bool) :
    (readConstraint c h).Satisfies x ↔ c.eval Language.symbolSemantics x = true := by
  rw [Cslib.Logic.PL.Constraint.eval, ← readConstraint_scope c h, List.map_ofFn]
  exact (Language.symbolSemantics_ofFn c.rel (x ∘ (readConstraint c h).scope)).symm

/-- Read the ordered constraints of any well-formed input as a multiset of occurrences. -/
def Language.readInstance {Γ : Language} {V : Type} (F : CSP Γ V)
    (hF : F.WellFormed Language.symbolArity) : Instance V :=
  (F.attach.map fun c => readConstraint c.val (hF c.val c.property) : List (Constraint V))

/-- The read constraints all belong to the given language. -/
theorem Language.readInstance_over {Γ : Language} {V : Type} (F : CSP Γ V)
    (hF : F.WellFormed Language.symbolArity) : (Language.readInstance F hF).Over Γ := by
  intro c hc
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hc)
  exact d.val.rel.property

/-- A satisfiability input and its multiset representation have the same solutions. -/
theorem Language.isSolution_readInstance_iff {Γ : Language} {V : Type} (F : CSP Γ V)
    (hF : F.WellFormed Language.symbolArity) (x : V → Bool) :
    (Language.readInstance F hF).IsSolution x ↔ F.eval Language.symbolSemantics x = true := by
  rw [CSP.eval, List.all_eq_true]
  constructor
  · intro h c hc
    exact (readConstraint_satisfies c (hF c hc) x).mp
      (h _ (Multiset.mem_coe.mpr (List.mem_map.mpr ⟨⟨c, hc⟩, List.mem_attach _ _, rfl⟩)))
  · intro h c hc
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hc)
    exact (readConstraint_satisfies d.val (hF d.val d.property) x).mpr (h d.val d.property)

private theorem readInstance_cons {Γ : Language} {V : Type}
    (c : Cslib.Logic.PL.Constraint Γ V) (F : CSP Γ V)
    (h : CSP.WellFormed Language.symbolArity (c :: F)) :
    Language.readInstance (c :: F) h =
      readConstraint c (h c List.mem_cons_self) ::ₘ
        Language.readInstance F (fun d hd => h d (List.mem_cons_of_mem _ hd)) := by
  simp only [Language.readInstance, List.attach_cons, List.map_cons, List.map_map,
    Function.comp_def]
  rfl

/-- Every paper instance over the language has a well-formed list representation, preserving
all occurrences. -/
theorem Language.exists_readInstance_eq {Γ : Language} {V : Type} (I : Instance V)
    (hI : I.Over Γ) :
    ∃ (F : CSP Γ V) (hF : F.WellFormed Language.symbolArity), Language.readInstance F hF = I := by
  induction I using Multiset.induction_on with
  | empty => exact ⟨[], by simp [CSP.WellFormed], rfl⟩
  | cons c I ih =>
    obtain ⟨F, hF, heq⟩ := ih (fun d hd => hI d (Multiset.mem_cons_of_mem hd))
    let p : Cslib.Logic.PL.Constraint Γ V :=
      ⟨⟨c.relation, hI c (Multiset.mem_cons_self _ _)⟩, List.ofFn c.scope⟩
    have hp : p.scope.length = Language.symbolArity p.rel := List.length_ofFn
    have hpF : CSP.WellFormed Language.symbolArity (p :: F) := by
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hp
      · exact hF d hd
    refine ⟨p :: F, hpF, ?_⟩
    rw [readInstance_cons, heq]
    congr 1
    cases c
    simp [readConstraint, p]

/-- The encoded decision problem agrees with satisfiability of the paper's instances. -/
theorem Language.mem_satProblem_iff {Γ : Language} (F : CSP Γ ℕ) :
    F ∈ Γ.satProblem ↔
      ∃ hF : F.WellFormed Language.symbolArity, (Language.readInstance F hF).Satisfiable := by
  rw [Language.satProblem, CSPSAT.mem_iff, CSP.Satisfiable]
  constructor
  · rintro ⟨hF, x, hx⟩
    exact ⟨hF, x, (Language.isSolution_readInstance_iff F hF x).mpr hx⟩
  · rintro ⟨hF, x, hx⟩
    exact ⟨hF, x, (Language.isSolution_readInstance_iff F hF x).mp hx⟩

/-- Schaefer's dichotomy for the paper's Boolean classes. The six classes admit a native
polynomial-time decision procedure, and all remaining languages are NP-complete. -/
theorem Language.schaefer_dichotomy {Γ : Language} (hΓ : Γ.WellFormed)
    (enc : Γ ↪ List Bool) :
    (Γ.SchaeferClass → Γ.satProblem ∈ P (encCSP enc encNat)) ∧
      (¬ Γ.SchaeferClass → NPComplete (encCSP enc encNat) Γ.satProblem) := by
  simpa only [Language.hasSchaeferPolymorphism_iff hΓ] using
    CSPSAT.schaefer_dichotomy enc Language.symbolArity Language.symbolSemantics

end

end Papers.arxiv_2609_32357
