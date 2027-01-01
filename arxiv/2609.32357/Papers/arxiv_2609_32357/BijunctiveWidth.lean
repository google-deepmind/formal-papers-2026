/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.LocalConsistency
public import PaperLib.Combinatorics.BooleanFunction.CNFFormula
import Mathlib.Tactic

/-!
# Bounded width for bijunctive Boolean languages

We prove the bijunctive sufficient condition in Proposition 2.9 of arXiv:2609.32357v1
by building an assignment whose two-variable restrictions belong to a local strategy.
-/

namespace Papers.arxiv_2609_32357

public section

open BooleanFunction

/-- A bijunctive relation has a CNF presentation with at most two literals per clause. -/
@[expose] def BooleanRelation.Bijunctive (R : BooleanRelation) : Prop :=
  ∃ F : Finset (Finset (Literal R.arity)), (∀ C ∈ F, C.card ≤ 2) ∧
    ∀ x, x ∈ R.tuples ↔ ∀ C ∈ F, evalClause C x = true

/-- A language is bijunctive if each of its relations is bijunctive. -/
@[expose] def Language.Bijunctive (Γ : Language) : Prop :=
  ∀ R ∈ Γ, R.Bijunctive

private theorem fill_restrict_eq {V : Type} [DecidableEq V] (p : PartialAssignment V)
    (U : Finset V) (hU : U ⊆ p.domain) {v : V} (hv : v ∈ U) :
    (p.restrict U hU).fill v = p.fill v := by
  simp [PartialAssignment.restrict, PartialAssignment.fill, hv, hU hv]

private theorem fill_eq_of_extends {V : Type} [DecidableEq V] {p q : PartialAssignment V}
    (h : q.Extends p) {v : V} (hv : v ∈ p.domain) : q.fill v = p.fill v := by
  obtain ⟨hsub, heq⟩ := h
  rw [← fill_restrict_eq q p.domain hsub hv, heq]

/-- The assignment agrees with a strategy member on each subset of size at most two. -/
private def PairCompatible {V : Type} [DecidableEq V] {I : Instance V} {ℓ : ℕ}
    (H : LocalStrategy I 2 ℓ) (x : V → Bool) (S : Finset V) : Prop :=
  ∀ T ⊆ S, T.card ≤ 2 → ∃ p ∈ H.family, p.domain = T ∧ ∀ v ∈ T, p.fill v = x v

private theorem exists_pairCompatible {V : Type} [DecidableEq V] {I : Instance V} {ℓ : ℕ}
    (H : LocalStrategy I 2 ℓ) (hℓ : 3 ≤ ℓ) (S : Finset V) : ∃ x, PairCompatible H x S := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => false, fun T hT hTcard => ?_⟩
    have hTe : T = ∅ := Finset.subset_empty.mp hT
    obtain ⟨p, hp, hdom⟩ := H.exists_on T (by omega)
    exact ⟨p, hp, hdom, fun v hv => by simp [hTe] at hv⟩
  | @insert v S hv ih =>
    obtain ⟨x, hx⟩ := ih
    by_contra h
    have hbad (b : Bool) :
        ∃ T ⊆ insert v S, T.card ≤ 2 ∧ v ∈ T ∧
          ¬ ∃ p ∈ H.family, p.domain = T ∧
            ∀ w ∈ T, p.fill w = Function.update x v b w := by
      have hn : ¬ PairCompatible H (Function.update x v b) (insert v S) :=
        fun hcompat => h ⟨_, hcompat⟩
      obtain ⟨T, hsub, hcard, hno⟩ : ∃ T ⊆ insert v S, T.card ≤ 2 ∧
          ¬ ∃ p ∈ H.family, p.domain = T ∧
            ∀ w ∈ T, p.fill w = Function.update x v b w := by
        simpa only [PairCompatible, not_forall, Classical.not_imp, exists_prop] using hn
      refine ⟨T, hsub, hcard, ?_, hno⟩
      by_contra hvT
      have hTS : T ⊆ S := by
        intro w hw
        rcases Finset.mem_insert.mp (hsub hw) with rfl | hwS
        · contradiction
        · exact hwS
      obtain ⟨p, hp, hdom, hval⟩ := hx T hTS hcard
      exact hno ⟨p, hp, hdom, fun w hw => by
        have hne : w ≠ v := fun he => hvT (he ▸ hw)
        rw [Function.update_of_ne hne]
        exact hval w hw⟩
    obtain ⟨T₀, hT₀, hc₀, hv₀, hno₀⟩ := hbad false
    obtain ⟨T₁, hT₁, hc₁, hv₁, hno₁⟩ := hbad true
    let U := T₀.erase v ∪ T₁.erase v
    have herase {T : Finset V} (hT : T ⊆ insert v S) : T.erase v ⊆ S := by
      intro w hw
      obtain ⟨hwv, hwt⟩ := Finset.mem_erase.mp hw
      exact (Finset.mem_insert.mp (hT hwt)).resolve_left hwv
    have hUS : U ⊆ S := Finset.union_subset (herase hT₀) (herase hT₁)
    have hcU : U.card ≤ 2 := by
      have hu := Finset.card_union_le (T₀.erase v) (T₁.erase v)
      rw [Finset.card_erase_of_mem hv₀, Finset.card_erase_of_mem hv₁] at hu
      exact hu.trans (by omega)
    obtain ⟨p, hp, hpU, hval⟩ := hx U hUS hcU
    obtain ⟨q, hq, hqdom, hqp⟩ := H.extensions p hp (hpU ▸ hcU)
      (insert v U) (hpU ▸ Finset.subset_insert _ _) (by
        have hci := Finset.card_insert_le v U
        omega)
    have hfit (T : Finset V) (hTU : T.erase v ⊆ U) :
        ∃ p' ∈ H.family, p'.domain = T ∧
          ∀ w ∈ T, p'.fill w = Function.update x v (q.fill v) w := by
      have hsub : T ⊆ q.domain := by
        intro w hw
        rw [hqdom]
        by_cases h : w = v
        · exact Finset.mem_insert.mpr (Or.inl h)
        · exact Finset.mem_insert.mpr (Or.inr (hTU (Finset.mem_erase.mpr ⟨h, hw⟩)))
      refine ⟨q.restrict T hsub, H.closedUnderRestriction q hq T hsub, rfl, ?_⟩
      intro w hw
      rw [fill_restrict_eq q T hsub hw]
      by_cases hwv : w = v
      · subst w
        simp
      · have hwU := hTU (Finset.mem_erase.mpr ⟨hwv, hw⟩)
        rw [Function.update_of_ne hwv, fill_eq_of_extends hqp (hpU ▸ hwU), hval w hwU]
    cases hbit : q.fill v
    · exact hno₀ (hbit ▸ hfit T₀ Finset.subset_union_left)
    · exact hno₁ (hbit ▸ hfit T₁ Finset.subset_union_right)

/-- The bijunctive sufficient condition for bounded width. -/
theorem Language.boundedWidth_of_bijunctive {Γ : Language} (hΓ : Γ.Bijunctive) :
    Γ.BoundedWidth := by
  classical
  refine ⟨2, max 3 Γ.maxArity, by omega, by omega, ?_⟩
  intro V _ _ I hI hH
  obtain ⟨H⟩ := hH
  obtain ⟨x, hx⟩ := exists_pairCompatible H (le_max_left _ _) Finset.univ
  refine ⟨x, fun c hc => ?_⟩
  obtain ⟨F, hFc, hFdef⟩ := hΓ c.relation (hI c hc)
  apply (hFdef _).mpr
  intro C hCF
  let U := C.image (fun l => c.scope l.var)
  have hcU : U.card ≤ 2 := Finset.card_image_le.trans (hFc C hCF)
  have hU : U ⊆ c.variables := by
    intro v hv
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image_of_mem _ (Finset.mem_univ l.var)
  have hcvar : c.variables.card ≤ max 3 Γ.maxArity := by
    calc
      c.variables.card ≤ c.relation.arity := by
        simpa only [Constraint.variables, Finset.card_univ, Fintype.card_fin] using
          (Finset.card_image_le (s := Finset.univ) (f := c.scope))
      _ ≤ Γ.maxArity := Language.arity_le_maxArity (hI c hc)
      _ ≤ _ := le_max_right _ _
  obtain ⟨p, hp, hpdom, hpval⟩ := hx U (Finset.subset_univ _) hcU
  obtain ⟨q, hq, hqdom, hqp⟩ :=
    H.extensions p hp (hpdom ▸ hcU) c.variables (hpdom ▸ hU) hcvar
  have hqscope : c.variables ⊆ q.domain := by rw [hqdom]
  have hqSat := H.localSatisfaction q hq c
    (Instance.mem_inducedOn.mpr ⟨hc, hqscope⟩)
  obtain ⟨l, hl, hqtrue⟩ := evalClause_eq_true_iff.mp ((hFdef _).mp hqSat C hCF)
  have hvar : c.scope l.var ∈ U := Finset.mem_image_of_mem _ hl
  have heq : q.fill (c.scope l.var) = x (c.scope l.var) :=
    (fill_eq_of_extends hqp (hpdom ▸ hvar)).trans (hpval _ hvar)
  exact evalClause_eq_true_iff.mpr ⟨l, hl, (Literal.eval_eq_true_iff _ _).mpr
    (heq.symm.trans ((Literal.eval_eq_true_iff _ _).mp hqtrue))⟩

end

end Papers.arxiv_2609_32357
