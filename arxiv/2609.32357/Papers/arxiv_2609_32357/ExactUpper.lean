/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.CSP
public import PaperLib.Combinatorics.BooleanFunction.CNFFormula
public import Mathlib.InformationTheory.Hamming

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Stable solvability for the structural classes

We characterize the clause forms of Definition 2.5 by closure under changing
coordinates towards a preferred value. The same construction supplies the
deterministic algorithm of section 3.1 and a bounded unsatisfiability witness.
-/

namespace Papers.arxiv_2609_32357

public section

open BooleanFunction (Literal evalClause evalClause_eq_true_iff)

/-- Definition 2.5. A CNF definition with only unit clauses and clauses of one polarity. -/
@[expose] def BooleanRelation.StrictlyEssential (R : BooleanRelation) (bias : Bool) : Prop :=
  ∃ F : Finset (Finset (Literal R.arity)),
    (∀ C ∈ F, C.card = 1 ∨ ∀ l ∈ C, l.polarity = bias) ∧
    ∀ a, a ∈ R.tuples ↔ ∀ C ∈ F, evalClause C a = true

/-- A tuple may change towards the preferred value at any positions where that value occurs
in some tuple of the relation. -/
@[expose] def BooleanRelation.SafeToFlip (R : BooleanRelation) (bias : Bool) : Prop :=
  ∀ a ∈ R.tuples, ∀ b : Fin R.arity → Bool,
    (∀ i, a i = bias → b i = bias) →
    (∀ i, b i = bias → ∃ d ∈ R.tuples, d i = bias) →
    b ∈ R.tuples

/-- The closure criterion is equivalent to the strict CNF form. -/
theorem BooleanRelation.strictlyEssential_iff_safeToFlip (R : BooleanRelation) (bias : Bool) :
    R.StrictlyEssential bias ↔ R.SafeToFlip bias := by
  classical
  constructor
  · rintro ⟨F, hF, hdef⟩ a ha b hab hb
    apply (hdef b).mpr
    intro C hC
    obtain ⟨l, hl, hla⟩ := evalClause_eq_true_iff.mp ((hdef a).mp ha C hC)
    apply evalClause_eq_true_iff.mpr
    refine ⟨l, hl, (Literal.eval_eq_true_iff _ _).mpr ?_⟩
    by_cases hp : l.polarity = bias
    · exact (hab l.var (by simpa [hp] using (Literal.eval_eq_true_iff _ _).mp hla)).trans hp.symm
    · have hunit : C.card = 1 := (hF C hC).resolve_right (fun hmono => hp (hmono l hl))
      obtain ⟨l', rfl⟩ := Finset.card_eq_one.mp hunit
      have hll' : l = l' := Finset.mem_singleton.mp hl
      by_contra hbl
      have hbb : b l.var = bias := by
        rw [Bool.eq_not_of_ne hbl, Bool.eq_not_of_ne hp, Bool.not_not]
      obtain ⟨d, hd, hdi⟩ := hb l.var hbb
      obtain ⟨k, hk, hkd⟩ := evalClause_eq_true_iff.mp ((hdef d).mp hd {l'} hC)
      have hkl : k = l := (Finset.mem_singleton.mp hk).trans hll'.symm
      exact hp (((Literal.eval_eq_true_iff _ _).mp (hkl ▸ hkd)).symm.trans hdi)
  · intro hflip
    let pins : Finset (Finset (Literal R.arity)) :=
      (Finset.univ.filter (fun i => ¬ ∃ d ∈ R.tuples, d i = bias)).image
        (fun i => {⟨i, !bias⟩})
    let clause (a : Fin R.arity → Bool) : Finset (Literal R.arity) :=
      (Finset.univ.filter (fun i => a i ≠ bias)).image (fun i => ⟨i, bias⟩)
    let exclusions : Finset (Finset (Literal R.arity)) :=
      (Finset.univ.filter (fun a => ¬ ∃ d ∈ R.tuples, ∀ i, d i = bias → a i = bias)).image
        clause
    refine ⟨pins ∪ exclusions, ?_, ?_⟩
    · intro C hC
      rcases Finset.mem_union.mp hC with hC | hC
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
        exact Or.inl (Finset.card_singleton _)
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hC
        exact Or.inr (fun l hl => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hl
          rfl)
    · intro b
      constructor
      · intro hb C hC
        apply evalClause_eq_true_iff.mpr
        rcases Finset.mem_union.mp hC with hC | hC
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hC
          have hbne : b i ≠ bias := fun h => (Finset.mem_filter.mp hi).2 ⟨b, hb, h⟩
          exact ⟨⟨i, !bias⟩, Finset.mem_singleton_self _,
            (Literal.eval_eq_true_iff _ _).mpr (Bool.eq_not_of_ne hbne)⟩
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hC
          have hnot := (Finset.mem_filter.mp ha).2
          have hex : ∃ i, b i = bias ∧ a i ≠ bias := by
            by_contra! hn
            exact hnot ⟨b, hb, hn⟩
          obtain ⟨i, hbi, hai⟩ := hex
          exact ⟨⟨i, bias⟩, Finset.mem_image.mpr
            ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hai⟩, rfl⟩,
            (Literal.eval_eq_true_iff _ _).mpr hbi⟩
      · intro hb
        have hex : ∃ d ∈ R.tuples, ∀ i, d i = bias → b i = bias := by
          by_contra hn
          have hC : clause b ∈ pins ∪ exclusions := Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, rfl⟩)
          obtain ⟨l, hl, hle⟩ := evalClause_eq_true_iff.mp (hb _ hC)
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hl
          exact (Finset.mem_filter.mp hi).2 ((Literal.eval_eq_true_iff _ _).mp hle)
        obtain ⟨d, hd, hdb⟩ := hex
        refine hflip d hd b hdb (fun i hi => ?_)
        by_contra hn
        have hC : ({⟨i, !bias⟩} : Finset (Literal R.arity)) ∈ pins ∪ exclusions :=
          Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, rfl⟩)
        obtain ⟨l, hl, hle⟩ := evalClause_eq_true_iff.mp (hb _ hC)
        obtain rfl := Finset.mem_singleton.mp hl
        have hi' := (Literal.eval_eq_true_iff _ _).mp hle
        cases bias <;> simp_all

/-- All relations of the language have the same strict CNF form. -/
@[expose] def Language.StrictlyEssential (Γ : Language) (bias : Bool) : Prop :=
  ∀ R ∈ Γ, R.StrictlyEssential bias

/-- The four classes in the Boolean finite-duality criterion (Proposition 2.6). -/
@[expose] def Language.Structural (Γ : Language) : Prop :=
  Γ.ValidAt false ∨ Γ.ValidAt true ∨ Γ.StrictlyEssential true ∨ Γ.StrictlyEssential false

/-- A constraint pins a variable away from the preferred bit when it uses that variable at
a position at which its relation never takes the preferred bit. -/
@[expose] def Constraint.Pins {V : Type} (c : Constraint V) (bias : Bool) (v : V) : Prop :=
  ∃ i, c.scope i = v ∧ ∀ a ∈ c.relation.tuples, a i ≠ bias

/-- The extremal assignment used in section 3.1. It defaults to the preferred bit
except at positions pinned by some constraint. -/
noncomputable def Instance.pinAssignment {V : Type} (I : Instance V) (bias : Bool) (v : V) :
    Bool := by
  classical
  exact if ∃ c ∈ I, Constraint.Pins c bias v then !bias else bias

/-- The extremal assignment gives the preferred bit exactly where there is no pin. -/
theorem Instance.pinAssignment_eq_bias_iff {V : Type} (I : Instance V) (bias : Bool) (v : V) :
    I.pinAssignment bias v = bias ↔ ¬ ∃ c ∈ I, Constraint.Pins c bias v := by
  classical
  by_cases h : ∃ c ∈ I, Constraint.Pins c bias v
  · cases bias <;> simp [Instance.pinAssignment, h]
  · simp [Instance.pinAssignment, h]

/-- The constant assignment solves every instance over a valid language. -/
theorem Instance.constant_isSolution {V : Type} {I : Instance V} {Γ : Language} {bias : Bool}
    (hΓ : Γ.ValidAt bias) (hI : I.Over Γ) : I.IsSolution (fun _ => bias) := by
  intro c hc
  exact hΓ c.relation (hI c hc)

/-- The extremal assignment solves a satisfiable instance over a strict CNF language. -/
theorem Instance.pinAssignment_isSolution {V : Type} {I : Instance V} {Γ : Language}
    {bias : Bool} (hΓ : Γ.StrictlyEssential bias) (hI : I.Over Γ) (hsat : I.Satisfiable) :
    I.IsSolution (I.pinAssignment bias) := by
  obtain ⟨x, hx⟩ := hsat
  intro c hc
  have hflip := (c.relation.strictlyEssential_iff_safeToFlip bias).mp (hΓ _ (hI c hc))
  refine hflip (fun i => x (c.scope i)) (hx c hc) (fun i => I.pinAssignment bias (c.scope i))
    (fun i hi => ?_) (fun i hi => ?_)
  · apply (I.pinAssignment_eq_bias_iff bias (c.scope i)).mpr
    rintro ⟨d, hd, j, heq, hj⟩
    exact hj _ (hx d hd) (by simpa only [heq] using hi)
  · by_contra h
    exact (I.pinAssignment_eq_bias_iff bias (c.scope i)).mp hi
      ⟨c, hc, i, rfl, fun a ha hai => h ⟨a, ha, hai⟩⟩

/-- A deletion affects the extremal assignment only in the deleted constraint's scope. -/
theorem Instance.hammingDist_pinAssignment_erase_le {V : Type} [Fintype V] [DecidableEq V]
    (I : Instance V) (c : Constraint V) (bias : Bool) :
    hammingDist (I.pinAssignment bias) (Instance.pinAssignment (I.erase c) bias) ≤
      c.relation.arity := by
  classical
  unfold hammingDist
  calc
    _ ≤ c.variables.card := Finset.card_le_card (by
      intro v hv
      by_contra hscope
      have hp : (∃ d ∈ I.erase c, Constraint.Pins d bias v) ↔
          ∃ d ∈ I, Constraint.Pins d bias v := by
        constructor
        · rintro ⟨d, hd, hpin⟩
          exact ⟨d, Multiset.mem_of_mem_erase hd, hpin⟩
        · rintro ⟨d, hd, hpin⟩
          have hdc : d ≠ c := by
            rintro rfl
            obtain ⟨i, hi, _⟩ := hpin
            exact hscope (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
          exact ⟨d, (Multiset.mem_erase_of_ne hdc).mpr hd, hpin⟩
      exact (Finset.mem_filter.mp hv).2 (by simp [Instance.pinAssignment, hp]))
    _ ≤ c.relation.arity := Finset.card_image_le.trans (by simp)

/-- Every strict CNF language has finite duality. An unsatisfiable instance is witnessed
by a constraint violated by the extremal assignment and one pinning constraint per position
that the extremal assignment sets away from the preferred bit. -/
theorem Language.finiteDuality_of_strictlyEssential {Γ : Language} {bias : Bool}
    (hΓ : Γ.StrictlyEssential bias) : Γ.FiniteDuality := by
  classical
  refine ⟨Γ.maxArity + Γ.maxArity * Γ.maxArity, ?_⟩
  intro V _ _ I hI hUnsat
  have hbad : ¬ ∀ c ∈ I, Constraint.Satisfies c (I.pinAssignment bias) :=
    fun h => hUnsat ⟨I.pinAssignment bias, h⟩
  obtain ⟨c, hc, hfail⟩ := by push Not at hbad; exact hbad
  let witness (i : Fin c.relation.arity) : Constraint V :=
    if h : ∃ d ∈ I, Constraint.Pins d bias (c.scope i) then h.choose else c
  have witness_mem (i : Fin c.relation.arity) : witness i ∈ I := by
    by_cases h : ∃ d ∈ I, Constraint.Pins d bias (c.scope i)
    · simpa only [witness, dite_eq_left h] using h.choose_spec.1
    · simpa only [witness, dite_eq_right h] using hc
  let U := c.variables ∪ Finset.univ.biUnion (fun i => (witness i).variables)
  let J := I.inducedOn U
  have hcJ : c ∈ J := Instance.mem_inducedOn.mpr ⟨hc, Finset.subset_union_left⟩
  have hwJ (i : Fin c.relation.arity) : witness i ∈ J := by
    refine Instance.mem_inducedOn.mpr ⟨witness_mem i, fun v hv => ?_⟩
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hv⟩)
  have hJ : J.Over Γ := fun d hd => hI d (Instance.mem_inducedOn.mp hd).1
  have hvars {d : Constraint V} (hd : d ∈ I) : d.variables.card ≤ Γ.maxArity :=
    (Finset.card_image_le.trans (by simp)).trans (Language.arity_le_maxArity (hI d hd))
  refine ⟨U, ?_, fun hSat => ?_⟩
  · calc
      U.card ≤ c.variables.card + (Finset.univ.biUnion (fun i => (witness i).variables)).card :=
        Finset.card_union_le _ _
      _ ≤ Γ.maxArity + ∑ i : Fin c.relation.arity, (witness i).variables.card :=
        Nat.add_le_add (hvars hc) Finset.card_biUnion_le
      _ ≤ Γ.maxArity + ∑ _i : Fin c.relation.arity, Γ.maxArity :=
        Nat.add_le_add_left (Finset.sum_le_sum fun i _ => hvars (witness_mem i)) _
      _ = Γ.maxArity + c.relation.arity * Γ.maxArity := by simp
      _ ≤ Γ.maxArity + Γ.maxArity * Γ.maxArity :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (Language.arity_le_maxArity (hI c hc))) _
  · have hSol := Instance.pinAssignment_isSolution hΓ hJ hSat
    apply hfail
    have heq (i : Fin c.relation.arity) :
        J.pinAssignment bias (c.scope i) = I.pinAssignment bias (c.scope i) := by
      by_cases h : ∃ d ∈ I, Constraint.Pins d bias (c.scope i)
      · have hp : Constraint.Pins (witness i) bias (c.scope i) := by
          simpa only [witness, dite_eq_left h] using h.choose_spec.2
        have h' : ∃ d ∈ J, Constraint.Pins d bias (c.scope i) := ⟨witness i, hwJ i, hp⟩
        simp [Instance.pinAssignment, h, h']
      · have h' : ¬ ∃ d ∈ J, Constraint.Pins d bias (c.scope i) := by
          rintro ⟨d, hd, hp⟩
          exact h ⟨d, (Instance.mem_inducedOn.mp hd).1, hp⟩
        simp [Instance.pinAssignment, h, h']
    change (fun i => I.pinAssignment bias (c.scope i)) ∈ c.relation.tuples
    have hSolc := hSol c hcJ
    change (fun i => J.pinAssignment bias (c.scope i)) ∈ c.relation.tuples at hSolc
    simpa only [heq] using hSolc

/-- A language in one of the four structural classes has finite duality. -/
theorem Language.finiteDuality_of_structural {Γ : Language} (hΓ : Γ.Structural) :
    Γ.FiniteDuality := by
  have hvalid (bias : Bool) (h : Γ.ValidAt bias) : Γ.FiniteDuality := by
    refine ⟨0, ?_⟩
    intro _ _ _ I hI hUnsat
    exact False.elim (hUnsat ⟨fun _ => bias, Instance.constant_isSolution h hI⟩)
  rcases hΓ with h | h | h | h
  · exact hvalid false h
  · exact hvalid true h
  · exact Language.finiteDuality_of_strictlyEssential h
  · exact Language.finiteDuality_of_strictlyEssential h

end

end Papers.arxiv_2609_32357
