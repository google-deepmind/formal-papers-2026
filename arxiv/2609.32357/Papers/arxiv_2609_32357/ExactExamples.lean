/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.StableUpper
public import Papers.arxiv_2609_32357.HornStability
public import Papers.arxiv_2609_32357.BijunctiveWidth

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

private def disequalityLanguage : Language := {neqRelation}

private theorem disequalityLanguage_wellFormed : disequalityLanguage.WellFormed := by
  refine ⟨Finset.singleton_nonempty _, fun R hR => ?_⟩
  obtain rfl := Finset.mem_singleton.mp hR
  exact ⟨by decide, ⟨neqFirst, neqFirst_mem⟩⟩

private theorem disequalityLanguage_not_structural : ¬ disequalityLanguage.Structural := by
  rintro (h | h | h | h)
  · exact neqRelation_not_valid false (h _ (Finset.mem_singleton_self _))
  · exact neqRelation_not_valid true (h _ (Finset.mem_singleton_self _))
  · exact neqRelation_not_strict true (h _ (Finset.mem_singleton_self _))
  · exact neqRelation_not_strict false (h _ (Finset.mem_singleton_self _))

private theorem disequalityLanguage_not_finiteDuality : ¬ disequalityLanguage.FiniteDuality :=
  fun h => disequalityLanguage_not_structural ((finiteDuality_iff_structural
    disequalityLanguage_wellFormed).mp h)

/-- Disequality witnesses the nonstructural regime with a well-formed language. -/
theorem exists_nonstructural_language :
    ∃ Γ : Language, Γ.WellFormed ∧ ¬ Γ.Structural ∧ ¬ Γ.FiniteDuality :=
  ⟨disequalityLanguage, disequalityLanguage_wellFormed, disequalityLanguage_not_structural,
    disequalityLanguage_not_finiteDuality⟩

open BooleanFunction (Literal evalClause evalClause_eq_true_iff)

private theorem mem_neqRelation_iff (x : Fin 2 → Bool) :
    x ∈ neqRelation.tuples ↔ x 0 ≠ x 1 := by
  change x ∈ ({neqFirst, neqSecond} : Finset (Fin 2 → Bool)) ↔ _
  rw [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl) <;> decide
  · intro h
    cases h₀ : x 0 <;> cases h₁ : x 1
    · exact False.elim (h (h₀.trans h₁.symm))
    · left
      funext i
      fin_cases i <;> simp [neqFirst, h₀, h₁]
    · right
      funext i
      fin_cases i <;> simp [neqSecond, h₀, h₁]
    · exact False.elim (h (h₀.trans h₁.symm))

private theorem neqRelation_bijunctive : neqRelation.Bijunctive := by
  let C : Bool → Finset (Literal 2) := fun b => {⟨0, b⟩, ⟨1, b⟩}
  change ∃ F : Finset (Finset (Literal 2)), (∀ D ∈ F, D.card ≤ 2) ∧
    ∀ x : Fin 2 → Bool, x ∈ ({neqFirst, neqSecond} : Finset _) ↔
      ∀ D ∈ F, evalClause D x = true
  refine ⟨{C false, C true}, ?_, ?_⟩
  · intro D hD
    have hle (b : Bool) : (C b).card ≤ 2 := by
      exact (Finset.card_insert_le _ _).trans_eq (by simp)
    rcases Finset.mem_insert.mp hD with rfl | h
    · exact hle false
    · rw [Finset.mem_singleton.mp h]
      exact hle true
  · intro x
    have hmem : x ∈ ({neqFirst, neqSecond} : Finset (Fin 2 → Bool)) ↔ x 0 ≠ x 1 :=
      mem_neqRelation_iff x
    have hc (b : Bool) : evalClause (C b) x = true ↔ x 0 = b ∨ x 1 = b := by
      simp [C, evalClause_eq_true_iff, Literal.eval_eq_true_iff]
    rw [hmem]
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, hc]
    cases h₀ : x 0 <;> cases h₁ : x 1 <;> simp_all

/-- Disequality demonstrates that finite duality is strictly more restrictive than bounded width. -/
theorem exists_boundedWidth_without_finiteDuality :
    ∃ Γ : Language, Γ.WellFormed ∧ Γ.BoundedWidth ∧ ¬ Γ.FiniteDuality := by
  refine ⟨disequalityLanguage, disequalityLanguage_wellFormed, ?_,
    disequalityLanguage_not_finiteDuality⟩
  apply Language.boundedWidth_of_bijunctive
  intro R hR
  obtain rfl := Finset.mem_singleton.mp hR
  exact neqRelation_bijunctive

private theorem pinRelation_hornAt (bit bias : Bool) : (pinRelation bit).HornAt bias := by
  let l : Literal 1 := ⟨0, bit⟩
  change ∃ F : Finset (Finset (Literal 1)),
    (∀ C ∈ F, (C.filter (fun l => l.polarity = bias)).card ≤ 1) ∧
    ∀ x : Fin 1 → Bool, x ∈ ({fun _ => bit} : Finset _) ↔ ∀ C ∈ F, evalClause C x = true
  refine ⟨{{l}}, ?_, ?_⟩
  · intro C hC
    have he : C = {l} := Finset.mem_singleton.mp hC
    rw [he]
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_singleton _)
  · intro x
    have hc : evalClause {l} x = true ↔ x 0 = bit := by
      simp [evalClause_eq_true_iff, Literal.eval_eq_true_iff, l]
    constructor
    · intro hx D hD
      obtain rfl := Finset.mem_singleton.mp hD
      exact hc.mpr (congrFun (Finset.mem_singleton.mp hx) 0)
    · intro hx
      apply Finset.mem_singleton.mpr
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      rw [hi]
      exact hc.mp (hx {l} (Finset.mem_singleton_self _))

/-- In either Horn orientation, one pin on a two-variable instance gives exactly one half
of an expected violation for the retention algorithm at `ε = 1`. -/
theorem exists_hornRetention_half_expectedViolations (bias : Bool) :
    ∃ (Γ : Language) (I : Instance (Fin 2)), Γ.WellFormed ∧ Γ.HornAt bias ∧
      I.Over Γ ∧ I.Satisfiable ∧ I.card = 1 ∧
      expectedViolations I (hornRetention bias 1 one_pos le_rfl I) = 1 / 2 := by
  classical
  let Γ : Language := {pinRelation bias}
  let c := pinConstraint 0 bias
  let I : Instance (Fin 2) := {c}
  have hΓ : Γ.WellFormed := by
    refine ⟨Finset.singleton_nonempty _, fun R hR => ?_⟩
    obtain rfl := Finset.mem_singleton.mp hR
    exact ⟨Nat.zero_lt_succ 0, ⟨_, Finset.mem_singleton_self _⟩⟩
  have hHorn : Γ.HornAt bias := by
    intro R hR
    obtain rfl := Finset.mem_singleton.mp hR
    exact pinRelation_hornAt bias bias
  have hI : I.Over Γ := by
    intro d hd
    obtain rfl := Multiset.mem_singleton.mp hd
    exact Finset.mem_singleton_self _
  have hSat : I.Satisfiable := by
    refine ⟨fun _ => bias, fun d hd => ?_⟩
    obtain rfl := Multiset.mem_singleton.mp hd
    exact Finset.mem_singleton_self _
  refine ⟨Γ, I, hΓ, hHorn, hI, hSat, Multiset.card_singleton _, ?_⟩
  have hfull := Instance.extremalAssignment_isSolution hHorn hI hSat c
    (Multiset.mem_singleton_self _)
  have hempty : ¬ c.Satisfies (Instance.extremalAssignment (0 : Instance (Fin 2)) bias) := by
    intro hx
    change (fun _ : Fin 1 => Instance.extremalAssignment (0 : Instance (Fin 2)) bias 0) ∈
      ({fun _ : Fin 1 => bias} : Finset _) at hx
    have heq := congrFun (Finset.mem_singleton.mp hx) (0 : Fin 1)
    have hall := (Instance.extremalAssignment_eq_bias_iff (0 : Instance (Fin 2)) bias 0).mp heq
    have hn := hall (fun _ => !bias) (fun _ hc => (Multiset.notMem_zero _ hc).elim)
    cases bias <;> contradiction
  have hv₀ : I.violations (Instance.extremalAssignment (0 : Instance (Fin 2)) bias) = 1 := by
    simp [Instance.violations, I, Multiset.filter_singleton, hempty]
  have hv₁ : I.violations (I.extremalAssignment bias) = 0 := by
    simp [Instance.violations, I, Multiset.filter_singleton, hfull]
  have hpow : I.powerset = (0 : Instance (Fin 2)) ::ₘ I ::ₘ 0 := by
    change ({c} : Instance (Fin 2)).powerset = _
    rw [← Multiset.cons_zero c, Multiset.powerset_cons]
    simp [I]
  have hw₀ := (averagedRetentionWeight_singleton c).2
  rw [expectedViolations, integral_hornRetention, hpow]
  simp only [Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons, Multiset.sum_zero,
    Hamming.ofHamming_toHamming, hv₀, hv₁, Nat.cast_one, Nat.cast_zero]
  change averagedRetentionWeight 1 ({c} : Instance (Fin 2)) 0 * 1 +
    (averagedRetentionWeight 1 ({c} : Instance (Fin 2)) {c} * 0 + 0) = 1 / 2
  simp only [hw₀, mul_one, mul_zero, add_zero]

end

end Papers.arxiv_2609_32357
