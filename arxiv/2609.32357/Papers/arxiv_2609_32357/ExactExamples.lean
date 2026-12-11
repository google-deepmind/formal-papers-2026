/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.StableUpper

import Papers.arxiv_2609_32357.Links
import Mathlib.Tactic.FinCases

/-!
# Examples of the two structural regimes

Both unary pins form a strictly essentially positive language with a nontrivial
sensitivity for the pin assignment. The disequality relation lies outside all
four structural classes.
-/

namespace Papers.arxiv_2609_32357

private def pinRelation (bit : Bool) : BooleanRelation := ⟨1, {fun _ => bit}⟩

private theorem pinRelation_strict (bit bias : Bool) :
    (pinRelation bit).StrictlyEssential bias := by
  apply (BooleanRelation.strictlyEssential_iff_safeToFlip _ _).mpr
  simp only [BooleanRelation.SafeToFlip, pinRelation]
  intro a ha b hab hb
  have ha' : a = fun _ => bit := Finset.mem_singleton.mp ha
  subst a
  apply Finset.mem_singleton.mpr
  funext i
  by_cases h : bit = bias
  · exact (hab i h).trans h.symm
  · by_contra hne
    have heq : b i = bias := by rw [Bool.eq_not_of_ne hne, Bool.eq_not_of_ne h, Bool.not_not]
    obtain ⟨d, hd, hdv⟩ := hb i heq
    have hd' : d = fun _ => bit := Finset.mem_singleton.mp hd
    exact h (by simpa only [hd'] using hdv)

private def pins : Language := {pinRelation false, pinRelation true}

private def pinConstraint (v : Fin 2) (bit : Bool) : Constraint (Fin 2) :=
  ⟨pinRelation bit, fun _ => v⟩

private def pinInstance : Instance (Fin 2) :=
  ↑[pinConstraint 0 false, pinConstraint 1 true]

private noncomputable def pinAlgorithm : DeterministicAlgorithm := fun I => I.pinAssignment true

public section

/-- There is a satisfiable instance in the structural regime with positive sensitivity for
the extremal assignment. -/
theorem exists_structural_instance_with_positive_sensitivity :
    ∃ (Γ : Language) (A : DeterministicAlgorithm) (I : Instance (Fin 2)),
      Γ.WellFormed ∧ Γ.Structural ∧ I.Over Γ ∧ I.Satisfiable ∧
        Solves A.toAlgorithm Γ ∧ 0 < averageSensitivity A.toAlgorithm I := by
  classical
  have hmem (c : Constraint (Fin 2)) : c ∈ pinInstance ↔
      c = pinConstraint 0 false ∨ c = pinConstraint 1 true := by simp [pinInstance]
  have hstrict : pins.StrictlyEssential true := by
    intro R h
    rcases (show R = pinRelation false ∨ R = pinRelation true by simpa [pins] using h) with
      rfl | rfl <;> exact pinRelation_strict _ _
  refine ⟨pins, pinAlgorithm, pinInstance, ?_, Or.inr (Or.inr (Or.inl hstrict)), ?_, ?_, ?_, ?_⟩
  · constructor
    · exact ⟨pinRelation false, by simp [pins]⟩
    · intro R h
      rcases (show R = pinRelation false ∨ R = pinRelation true by simpa [pins] using h) with
        rfl | rfl <;> exact ⟨by decide, ⟨_, Finset.mem_singleton_self _⟩⟩
  · intro c hc
    rcases (hmem c).mp hc with rfl | rfl <;> simp [pins, pinConstraint]
  · refine ⟨fun v => decide (v = 1), fun c hc => ?_⟩
    rcases (hmem c).mp hc with rfl | rfl <;> decide
  · apply (deterministic_solves_iff pinAlgorithm pins).mpr
    intro _ _ _ I hI hs
    exact Instance.pinAssignment_isSolution hstrict hI hs
  · let c := pinConstraint 0 false
    have hpin : Constraint.Pins c true 0 := by
      simp only [Constraint.Pins, c, pinConstraint, pinRelation]
      refine ⟨0, trivial, fun a ha => ?_⟩
      have ha' : a = fun _ => false := Finset.mem_singleton.mp ha
      simp [ha']
    have horig : pinAlgorithm pinInstance 0 ≠ true := by
      change pinInstance.pinAssignment true 0 ≠ true
      exact fun h => (pinInstance.pinAssignment_eq_bias_iff true 0).mp h
        ⟨c, (hmem c).mpr (Or.inl rfl), hpin⟩
    have hdel : pinAlgorithm (pinInstance.erase c) 0 = true := by
      apply (Instance.pinAssignment_eq_bias_iff _ _ _).mpr
      rintro ⟨d, hd, j, hj, _⟩
      have hd' : d = pinConstraint 1 true := by simpa [pinInstance, c] using hd
      subst d
      exact (by decide : (1 : Fin 2) ≠ 0) hj
    have hdist : 0 < hammingDist (pinAlgorithm pinInstance) (pinAlgorithm (pinInstance.erase c)) :=
      hammingDist_pos.mpr (fun heq => horig ((congrFun heq 0).trans hdel))
    rw [averageSensitivity_toAlgorithm_eq_div pinAlgorithm pinInstance (by decide)]
    apply div_pos _ (by exact_mod_cast (by decide : 0 < pinInstance.card))
    simp only [pinInstance, Multiset.map_coe, Multiset.sum_coe, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    exact add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr hdist) (Nat.cast_nonneg _)

private def neqFirst : Fin 2 → Bool := fun i => decide (i = 1)

private def neqSecond : Fin 2 → Bool := fun i => decide (i = 0)

private def neqRelation : BooleanRelation := ⟨2, {neqFirst, neqSecond}⟩

private theorem neqFirst_mem : neqFirst ∈ neqRelation.tuples := by
  change neqFirst ∈ ({neqFirst, neqSecond} : Finset (Fin 2 → Bool))
  exact Finset.mem_insert_self _ _

private theorem neqSecond_mem : neqSecond ∈ neqRelation.tuples := by
  change neqSecond ∈ ({neqFirst, neqSecond} : Finset (Fin 2 → Bool))
  exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

private theorem neqRelation_not_valid (bit : Bool) : (fun _ => bit) ∉ neqRelation.tuples := by
  cases bit <;> decide

private theorem neqRelation_not_strict (bit : Bool) : ¬ neqRelation.StrictlyEssential bit := by
  intro h
  have hflip := (BooleanRelation.strictlyEssential_iff_safeToFlip _ _).mp h
  apply neqRelation_not_valid bit
  refine hflip neqFirst neqFirst_mem (fun _ => bit) (fun _ _ => rfl) (fun i => ?_)
  intro _
  fin_cases i <;> cases bit
  · exact ⟨neqFirst, neqFirst_mem, by decide⟩
  · exact ⟨neqSecond, neqSecond_mem, by decide⟩
  · exact ⟨neqSecond, neqSecond_mem, by decide⟩
  · exact ⟨neqFirst, neqFirst_mem, by decide⟩

/-- Disequality witnesses the nonstructural regime with a well-formed language. -/
theorem exists_nonstructural_language :
    ∃ Γ : Language, Γ.WellFormed ∧ ¬ Γ.Structural ∧ ¬ Γ.FiniteDuality := by
  let Γ : Language := {neqRelation}
  have hΓ : Γ.WellFormed := by
    refine ⟨Finset.singleton_nonempty _, fun R hR => ?_⟩
    obtain rfl := Finset.mem_singleton.mp hR
    exact ⟨by decide, ⟨neqFirst, neqFirst_mem⟩⟩
  have hbad : ¬ Γ.Structural := by
    rintro (h | h | h | h)
    · exact neqRelation_not_valid false (h _ (Finset.mem_singleton_self _))
    · exact neqRelation_not_valid true (h _ (Finset.mem_singleton_self _))
    · exact neqRelation_not_strict true (h _ (Finset.mem_singleton_self _))
    · exact neqRelation_not_strict false (h _ (Finset.mem_singleton_self _))
  exact ⟨Γ, hΓ, hbad, fun hfd => hbad ((finiteDuality_iff_structural hΓ).mp hfd)⟩

end

end Papers.arxiv_2609_32357
