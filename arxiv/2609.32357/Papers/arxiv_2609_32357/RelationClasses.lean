/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.HornWidth
public import Papers.arxiv_2609_32357.BijunctiveWidth
public import PaperLib.Data.Bool.HornKromAffineThreshold.HornKromThreshold
import Mathlib.Tactic

/-!
# Boolean relation classes and coordinatewise operations

The syntactic relation classes of Definition 2.2 and their closure properties,
using PaperLib's Horn, Krom and affine characterizations.
-/

namespace Papers.arxiv_2609_32357

public section

open BooleanFunction PaperLib.Data.Bool

/-- Affine relations are solution sets of linear equations over the two-element field. -/
@[expose] def BooleanRelation.Affine (R : BooleanRelation) : Prop :=
  ∃ E : AffineBoolSystem R.arity, ∀ x, x ∈ R.tuples ↔ E.Satisfies x

/-- A self-dual relation is closed under simultaneous complementation of all coordinates. -/
@[expose] def BooleanRelation.SelfDual (R : BooleanRelation) : Prop :=
  ∀ x, x ∈ R.tuples ↔ (fun i => !(x i)) ∈ R.tuples

/-- The equivalent ternary-parity characterization of affine relations. -/
theorem BooleanRelation.affine_iff_closedUnderAffineXor (R : BooleanRelation) :
    R.Affine ↔ ClosedUnderAffineXor (R.tuples : Set (Fin R.arity → Bool)) := by
  rw [closedUnderAffineXor_iff_exists_affineBoolSystem]
  constructor
  · rintro ⟨E, hE⟩
    refine ⟨E, Set.ext fun x => ?_⟩
    rw [AffineBoolSystem.mem_solutionSet_iff, Finset.mem_coe]
    exact (hE x).symm
  · rintro ⟨E, hE⟩
    refine ⟨E, fun x => ?_⟩
    rw [← AffineBoolSystem.mem_solutionSet_iff, hE]
    rfl

private def recode (bias value : Bool) : Bool := if bias then value else !value

private theorem recode_true (bias value : Bool) : recode bias value = true ↔ value = bias := by
  cases bias <;> cases value <;> decide

private theorem recode_involutive (bias value : Bool) :
    recode bias (recode bias value) = value := by
  cases bias <;> cases value <;> decide

private theorem recode_meet (bias : Bool) {V : Type} (x y : V → Bool) (v : V) :
    recode bias (x v && y v) =
      meetAt bias (fun i => recode bias (x i)) (fun i => recode bias (y i)) v := by
  cases bias <;> cases h : x v <;> cases h' : y v <;> simp [recode, meetAt, h, h']

private def negativeLiterals {n : ℕ} (bias : Bool) (C : HornClause n) : Finset (Literal n) :=
  C.negVars.toFinset.image fun i => ⟨i, !bias⟩

private def hornClauseLiterals {n : ℕ} (bias : Bool) (C : HornClause n) : Finset (Literal n) :=
  match C.posVar with
  | none => negativeLiterals bias C
  | some j => insert ⟨j, bias⟩ (negativeLiterals bias C)

private theorem negativeLiterals_eval {n : ℕ} (bias : Bool) (C : HornClause n)
    (x : Fin n → Bool) :
    evalClause (negativeLiterals bias C) x = true ↔ ∃ i ∈ C.negVars, x i ≠ bias := by
  rw [evalClause_eq_true_iff]
  constructor
  · rintro ⟨l, hl, he⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hl
    have heq := (Literal.eval_eq_true_iff _ _).mp he
    exact ⟨i, List.mem_toFinset.mp hi, by
      cases bias <;> simp_all⟩
  · rintro ⟨i, hi, he⟩
    exact ⟨⟨i, !bias⟩, Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hi),
      (Literal.eval_eq_true_iff _ _).mpr (Bool.eq_not_of_ne he)⟩

private theorem evalClause_insert_iff {n : ℕ} (l : Literal n) (S : Finset (Literal n))
    (x : Fin n → Bool) :
    evalClause (insert l S) x = true ↔ l.eval x = true ∨ evalClause S x = true := by
  simp only [evalClause_eq_true_iff]
  constructor
  · rintro ⟨l', hmem, heval⟩
    rcases Finset.mem_insert.mp hmem with rfl | hmem
    · exact Or.inl heval
    · exact Or.inr ⟨_, hmem, heval⟩
  · rintro (h | ⟨l', hmem, heval⟩)
    · exact ⟨_, Finset.mem_insert_self _ _, h⟩
    · exact ⟨_, Finset.mem_insert_of_mem hmem, heval⟩

private theorem hornClauseLiterals_eval {n : ℕ} (bias : Bool) (C : HornClause n)
    (x : Fin n → Bool) :
    evalClause (hornClauseLiterals bias C) x = true ↔
      C.Satisfies (fun i => recode bias (x i)) := by
  rw [HornClause.satisfies_iff]
  cases h : C.posVar with
  | none =>
    simp only [hornClauseLiterals, h, recode_true, negativeLiterals_eval]
    constructor
    · rintro ⟨i, hi, hne⟩ hall
      exact hne (hall i hi)
    · intro h
      by_contra hn
      exact h fun i hi => by
        by_contra he
        exact hn ⟨i, hi, he⟩
  | some j =>
    simp only [hornClauseLiterals, h, evalClause_insert_iff, negativeLiterals_eval,
      Literal.eval_eq_true_iff, recode_true]
    constructor
    · rintro (hpos | ⟨i, hi, hne⟩) hall
      · exact hpos
      · exact (hne (hall i hi)).elim
    · intro hpos
      by_cases hall : ∀ i ∈ C.negVars, x i = bias
      · exact Or.inl (hpos hall)
      · push Not at hall
        exact Or.inr hall

private theorem hornClauseLiterals_card {n : ℕ} (bias : Bool) (C : HornClause n) :
    ((hornClauseLiterals bias C).filter fun l => l.polarity = bias).card ≤ 1 := by
  classical
  have hn : ((negativeLiterals bias C).filter fun l => l.polarity = bias) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro l hl
    obtain ⟨hl, he⟩ := Finset.mem_filter.mp hl
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hl
    cases bias <;> contradiction
  cases hp : C.posVar with
  | none => simp [hornClauseLiterals, hp, hn]
  | some v => simp [hornClauseLiterals, hp, Finset.filter_insert, hn]

/-- Closure under conjunction, respectively disjunction, yields a Horn, respectively dual-Horn,
CNF with the given polarity. -/
theorem BooleanRelation.hornAt_of_meetAt {R : BooleanRelation} (bias : Bool)
    (hR : ∀ x ∈ R.tuples, ∀ y ∈ R.tuples, meetAt bias x y ∈ R.tuples) : R.HornAt bias := by
  classical
  let S : Set (Fin R.arity → Bool) := {x | (fun i => recode bias (x i)) ∈ R.tuples}
  have hc : ClosedUnderBitwiseAnd S := by
    rw [closedUnderBitwiseAnd_iff]
    intro x hx y hy
    change (fun i => recode bias (x i && y i)) ∈ R.tuples
    simp_rw [recode_meet]
    exact hR _ hx _ hy
  obtain ⟨F, hF⟩ := (closedUnderBitwiseAnd_iff_exists_hornFormula S).mp hc
  refine ⟨F.toFinset.image (hornClauseLiterals bias), ?_, ?_⟩
  · intro C hC
    obtain ⟨D, _, rfl⟩ := Finset.mem_image.mp hC
    exact hornClauseLiterals_card bias D
  · intro x
    have heq : x ∈ R.tuples ↔ (fun i => recode bias (x i)) ∈ S := by
      change x ∈ R.tuples ↔ (fun i => recode bias (recode bias (x i))) ∈ R.tuples
      simp [recode_involutive]
    rw [heq, ← hF, HornFormula.mem_solutionSet_iff, HornFormula.satisfies_iff]
    constructor
    · intro h C hC
      obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hC
      exact (hornClauseLiterals_eval bias D x).mpr (h D (List.mem_toFinset.mp hD))
    · intro h C hC
      exact (hornClauseLiterals_eval bias C x).mp
        (h _ (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hC)))

private def twoSATClauseLiterals {n : ℕ} (C : TwoSAT.Clause (Fin n)) : Finset (Literal n) :=
  {⟨C.fst.var, C.fst.polarity⟩, ⟨C.snd.var, C.snd.polarity⟩}

private theorem twoSATClauseLiterals_eval {n : ℕ} (C : TwoSAT.Clause (Fin n)) (x : Fin n → Bool) :
    evalClause (twoSATClauseLiterals C) x = true ↔ C.eval x = true := by
  rw [twoSATClauseLiterals, evalClause_insert_iff]
  simp [evalClause_eq_true_iff, Literal.eval_eq_true_iff, TwoSAT.Clause.eval_def,
    TwoSAT.SignedLit.eval_eq_true_iff]

/-- A nonempty relation closed under ternary majority has a 2-CNF definition. -/
theorem BooleanRelation.bijunctive_of_majority {R : BooleanRelation}
    (hne : R.tuples.Nonempty) (hR : ClosedUnderMajority (R.tuples : Set (Fin R.arity → Bool))) :
    R.Bijunctive := by
  classical
  obtain ⟨F, hF⟩ :=
    (closedUnderMajority_iff_exists_twoSATFormula _ (Or.inl (by exact hne))).mp hR
  let G := F.toFinset.image twoSATClauseLiterals
  refine ⟨G, ?_, ?_⟩
  · intro C hC
    obtain ⟨D, _, rfl⟩ := Finset.mem_image.mp hC
    exact Finset.card_insert_le _ _ |>.trans (by simp)
  · intro x
    change x ∈ (R.tuples : Set (Fin R.arity → Bool)) ↔ _
    rw [hF, TwoSAT.Formula.Satisfies]
    constructor
    · intro h C hC
      obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hC
      exact (twoSATClauseLiterals_eval D x).mpr (h D (Set.mem_toFinset.mp hD))
    · intro h C hC
      exact (twoSATClauseLiterals_eval C x).mp
        (h _ (Finset.mem_image_of_mem _ (Set.mem_toFinset.mpr hC)))

end

end Papers.arxiv_2609_32357
