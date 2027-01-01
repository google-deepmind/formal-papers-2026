/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.CSP
public import PaperLib.Combinatorics.BooleanFunction.CNFFormula
public import Mathlib.InformationTheory.Hamming

/-!
# Extremal solutions for Horn and dual-Horn CSPs

The same polarity parameter covers both cases of section 4.1. We prove that
the least Horn solution and the greatest dual-Horn solution exist on satisfiable
instances, and that their changes under constraint insertion can be counted by
the increase in the number of coordinates equal to the distinguished polarity.
-/

namespace Papers.arxiv_2609_32357

public section

open BooleanFunction (Literal evalClause evalClause_eq_true_iff)

/-- A Horn (`bias = true`) or dual-Horn (`bias = false`) CNF definition. -/
@[expose] def BooleanRelation.HornAt (R : BooleanRelation) (bias : Bool) : Prop :=
  ∃ F : Finset (Finset (Literal R.arity)),
    (∀ C ∈ F, (C.filter (fun l => l.polarity = bias)).card ≤ 1) ∧
    ∀ a, a ∈ R.tuples ↔ ∀ C ∈ F, evalClause C a = true

/-- Every relation in the language has the indicated Horn form. -/
@[expose] def Language.HornAt (Γ : Language) (bias : Bool) : Prop :=
  ∀ R ∈ Γ, R.HornAt bias

/-- Pointwise conjunction when the distinguished polarity is true and disjunction
when it is false. -/
@[expose] def meetAt {V : Type} (bias : Bool) (x y : V → Bool) (v : V) : Bool :=
  if x v = bias ∧ y v = bias then bias else !bias

/-- Both assignments must take the distinguished bit for the meet to take it. -/
theorem meetAt_eq_bias_iff {V : Type} (bias : Bool) (x y : V → Bool) (v : V) :
    meetAt bias x y v = bias ↔ x v = bias ∧ y v = bias := by
  by_cases h : x v = bias ∧ y v = bias
  · simp [meetAt, h]
  · cases bias <;> simp [meetAt, h]

/-- Horn relations are closed under conjunction and dual-Horn relations under disjunction. -/
theorem BooleanRelation.meetAt_mem {R : BooleanRelation} {bias : Bool} {x y : Fin R.arity → Bool}
    (hR : R.HornAt bias) (hx : x ∈ R.tuples) (hy : y ∈ R.tuples) :
    meetAt bias x y ∈ R.tuples := by
  obtain ⟨F, hF, hdef⟩ := hR
  apply (hdef _).mpr
  intro C hC
  obtain ⟨l, hl, hlx⟩ := evalClause_eq_true_iff.mp ((hdef x).mp hx C hC)
  obtain ⟨r, hr, hry⟩ := evalClause_eq_true_iff.mp ((hdef y).mp hy C hC)
  apply evalClause_eq_true_iff.mpr
  have hx' := (Literal.eval_eq_true_iff l x).mp hlx
  have hy' := (Literal.eval_eq_true_iff r y).mp hry
  have opp (s : Literal R.arity) (hs : s.polarity ≠ bias)
      (hsat : x s.var = s.polarity ∨ y s.var = s.polarity) :
      (s.eval (meetAt bias x y)) = true := by
    apply (Literal.eval_eq_true_iff _ _).mpr
    have hn : meetAt bias x y s.var ≠ bias := by
      intro heq
      obtain ⟨ha, hb⟩ := (meetAt_eq_bias_iff bias x y _).mp heq
      exact hsat.elim (fun h => hs (h.symm.trans ha)) (fun h => hs (h.symm.trans hb))
    exact (Bool.eq_not_of_ne hn).trans (Bool.eq_not_of_ne hs).symm
  by_cases hlbias : l.polarity = bias
  · by_cases hrbias : r.polarity = bias
    · have heq : l = r := (Finset.card_le_one.mp (hF C hC)) l
        (Finset.mem_filter.mpr ⟨hl, hlbias⟩) r (Finset.mem_filter.mpr ⟨hr, hrbias⟩)
      refine ⟨l, hl, (Literal.eval_eq_true_iff _ _).mpr ?_⟩
      rw [hlbias]
      exact (meetAt_eq_bias_iff bias x y _).mpr
        ⟨hx'.trans hlbias, by rw [heq]; exact hy'.trans hrbias⟩
    · exact ⟨r, hr, opp r hrbias (Or.inr hy')⟩
  · exact ⟨l, hl, opp l hlbias (Or.inl hx')⟩

/-- Closure of the solution space under pointwise conjunction or disjunction. -/
theorem Instance.isSolution_meetAt {V : Type} {I : Instance V} {Γ : Language} {bias : Bool}
    {x y : V → Bool} (hΓ : Γ.HornAt bias) (hI : I.Over Γ) (hx : I.IsSolution x)
    (hy : I.IsSolution y) : I.IsSolution (meetAt bias x y) := by
  intro c hc
  exact BooleanRelation.meetAt_mem (hΓ _ (hI c hc)) (hx c hc) (hy c hc)

/-- Put the distinguished bit at a position exactly when it is forced by all solutions. -/
noncomputable def Instance.extremalAssignment {V : Type} (I : Instance V) (bias : Bool)
    (v : V) : Bool := by
  classical
  exact if ∀ x, I.IsSolution x → x v = bias then bias else !bias

/-- Characterization of the distinguished coordinates of the extremal assignment. -/
theorem Instance.extremalAssignment_eq_bias_iff {V : Type} (I : Instance V) (bias : Bool)
    (v : V) : I.extremalAssignment bias v = bias ↔ ∀ x, I.IsSolution x → x v = bias := by
  classical
  by_cases h : ∀ x, I.IsSolution x → x v = bias
  · simp [Instance.extremalAssignment]
  · cases bias <;> simp [Instance.extremalAssignment, h]

/-- The extremal assignment is a solution on any satisfiable instance of the Horn form. -/
theorem Instance.extremalAssignment_isSolution {V : Type} [Finite V] {I : Instance V}
    {Γ : Language} {bias : Bool} (hΓ : Γ.HornAt bias) (hI : I.Over Γ)
    (hsat : I.Satisfiable) : I.IsSolution (I.extremalAssignment bias) := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨x₀, hx₀⟩ := hsat
  have hfold (S : Finset (V → Bool)) (hS : ∀ x ∈ S, I.IsSolution x) :
      ∃ z, I.IsSolution z ∧ ∀ v, z v = bias ↔ x₀ v = bias ∧ ∀ x ∈ S, x v = bias := by
    induction S using Finset.induction_on with
    | empty => exact ⟨x₀, hx₀, by simp⟩
    | @insert x S hx ih =>
      obtain ⟨z, hz, hzb⟩ := ih (fun y hy => hS y (Finset.mem_insert_of_mem hy))
      refine ⟨meetAt bias x z, Instance.isSolution_meetAt hΓ hI (hS x (by simp)) hz, ?_⟩
      intro v
      simp [meetAt_eq_bias_iff, hzb, and_left_comm]
  let S := Finset.univ.filter I.IsSolution
  obtain ⟨z, hz, hzb⟩ := hfold S (fun _ hx => (Finset.mem_filter.mp hx).2)
  have heq : z = I.extremalAssignment bias := by
    funext v
    have hbool : z v = bias ↔ I.extremalAssignment bias v = bias := by
      rw [hzb, I.extremalAssignment_eq_bias_iff]
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨And.right, fun h => ⟨h x₀ hx₀, h⟩⟩
    by_cases h : z v = bias
    · exact h.trans (hbool.mp h).symm
    · exact (Bool.eq_not_of_ne h).trans (Bool.eq_not_of_ne (mt hbool.mpr h)).symm
  exact heq ▸ hz

/-- Letting more constraints act can only increase the coordinates taking the distinguished
polarity. This is the monotonicity used in the sensitivity estimate. -/
theorem Instance.extremalAssignment_monotone {V : Type} {I J : Instance V} (hIJ : I ≤ J)
    (bias : Bool) (v : V) : I.extremalAssignment bias v = bias →
      J.extremalAssignment bias v = bias := by
  rw [I.extremalAssignment_eq_bias_iff, J.extremalAssignment_eq_bias_iff]
  exact fun h x hx => h x (Instance.isSolution_of_le hIJ hx)

/-- The distinguished coordinates can change only from absent to present under insertion,
so the Hamming distance is the difference of the respective cardinalities. -/
theorem Instance.hammingDist_extremalAssignment_eq_sub {V : Type} [Fintype V] {I J : Instance V}
    (hIJ : I ≤ J) (bias : Bool) :
    hammingDist (I.extremalAssignment bias) (J.extremalAssignment bias) =
      (Finset.univ.filter (fun v => J.extremalAssignment bias v = bias)).card -
        (Finset.univ.filter (fun v => I.extremalAssignment bias v = bias)).card := by
  classical
  let S := Finset.univ.filter (fun v => I.extremalAssignment bias v = bias)
  let T := Finset.univ.filter (fun v => J.extremalAssignment bias v = bias)
  have hST : S ⊆ T := by
    intro v hv
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact Instance.extremalAssignment_monotone hIJ bias v hv
  rw [← Finset.card_sdiff_of_subset hST]
  unfold hammingDist
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, T, S]
  have h := Instance.extremalAssignment_monotone hIJ bias v
  generalize I.extremalAssignment bias v = a at h ⊢
  generalize J.extremalAssignment bias v = b at h ⊢
  cases a <;> cases b <;> cases bias <;> simp_all

end

end Papers.arxiv_2609_32357
