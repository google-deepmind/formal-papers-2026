module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.RandomFormula
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-!
# Averaging literal signs

Lemma 3.4 in `chapter/supporting_trees.tex`. The independent sign bits are indexed
by clause occurrence and variable in that occurrence's fixed scope. For any assignment
there is exactly one outcome forcing the designated variable in every clause.
-/

namespace Papers.arxiv_2611_05981

public section

open Finset

variable {n k m r : ℕ} {F : Formula n m} {s : Fin r → Scope n k}
  {v : Fin r → Fin n} {A : Finset (Assignment n)} {B : Finset (Fin n)}

/-- Independent sign choices on all the fixed scopes. -/
abbrev SignChoices (s : Fin r → Scope n k) := (j : Fin r) → ↥(s j).val → Bool

theorem card_signChoices (s : Fin r → Scope n k) :
    Fintype.card (SignChoices s) = 2 ^ (k * r) := by
  unfold SignChoices
  rw [Fintype.card_pi]
  simp only [card_signs, prod_const, card_fin, pow_mul]

/-- Clauses obtained by filling in signs on the given scopes. -/
def signedClauses (s : Fin r → Scope n k) (a : SignChoices s) : Formula n r :=
  fun j ↦ drawClause (n := n) (k := k) ⟨s j, a j⟩

/-- Exactly the designated literal should be true under `x` in each new clause. -/
def forcingSigns (s : Fin r → Scope n k) (v : Fin r → Fin n) (x : Assignment n) :
    SignChoices s :=
  fun j i ↦ if i.val = v j then x i else !x i

theorem forces_iff_signs_eq (hv : ∀ j, v j ∈ (s j).val) (a : SignChoices s)
    (x : Assignment n) :
    (∀ j, Forces (signedClauses s a j) x (v j)) ↔ forcingSigns s v x = a := by
  have hi (j : Fin r) (i : ↥(s j).val) :
      i.val ∈ sat (signedClauses s a j) x ↔ x i = a j i := by
    simp [signedClauses, drawClause, i.property]
  constructor
  · intro h
    funext j i
    have heq := hi j i
    rw [show sat (signedClauses s a j) x = {v j} from h j, mem_singleton] at heq
    by_cases h' : i.val = v j
    · exact (ite_eq_left h').trans (heq.mp h')
    · have hne : x i ≠ a j i := mt heq.mpr h'
      exact (ite_eq_right h').trans (Bool.eq_not_iff.mpr hne.symm).symm
  · rintro rfl j
    apply Finset.ext
    intro i
    by_cases h : i ∈ (s j).val
    · rw [hi j ⟨i, h⟩, mem_singleton]
      by_cases h' : i = v j <;> simp [forcingSigns, h']
    · have h' : i ≠ v j := fun e ↦ h (e.symm ▸ hv j)
      simp [signedClauses, drawClause, h, h']

/-- Restrict an event to the given assignment on `B`. -/
def pinned (B : Finset (Fin n)) (τ : ↥B → Bool) (A : Finset (Assignment n)) :
    Finset (Assignment n) :=
  A.filter fun x ↦ B.restrict x = τ

/-- The part of `A` on which each added clause forces its designated variable. -/
def forcedPart (s : Fin r → Scope n k) (v : Fin r → Fin n) (a : SignChoices s)
    (A : Finset (Assignment n)) : Finset (Assignment n) :=
  A.filter fun x ↦ ∀ j, Forces (signedClauses s a j) x (v j)

/-- Solutions after adjoining the newly signed clauses to the base formula. -/
def extendedSolutions (F : Formula n m) (s : Fin r → Scope n k) (a : SignChoices s) :
    Finset (Assignment n) :=
  solutions F univ ∩ solutions (signedClauses s a) univ

/-- The uniform solution mass of `S ∩ A`. Every assignment counted in the numerator
satisfies the added clauses by forcing. Unsatisfiable outcomes contribute zero. -/
noncomputable def forcingMass (F : Formula n m) (s : Fin r → Scope n k)
    (v : Fin r → Fin n) (a : SignChoices s) (A : Finset (Assignment n)) : ℝ :=
  if (extendedSolutions F s a).Nonempty then
    ((forcedPart s v a (A ∩ solutions F univ)).card : ℝ) / (extendedSolutions F s a).card
  else 0

private theorem sum_card_fibers {X Y : Type*} [Fintype Y] [DecidableEq Y]
    (A : Finset X) (f : X → Y) :
    ∑ y, ((A.filter fun x ↦ f x = y).card : ℝ) = A.card := by
  rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
  simp

/-- Double counting over sign outcomes counts every assignment once. -/
theorem sum_card_forcedPart (hv : ∀ j, v j ∈ (s j).val) (A : Finset (Assignment n)) :
    ∑ a : SignChoices s, ((forcedPart s v a A).card : ℝ) = A.card := by
  have heq (a : SignChoices s) :
      forcedPart s v a A = A.filter fun x ↦ forcingSigns s v x = a := by
    ext x
    simp only [forcedPart, mem_filter, forces_iff_signs_eq hv]
  simp only [heq]
  exact sum_card_fibers A (forcingSigns s v)

/-- Whenever one assignment contributes, every pinned base solution satisfies
the new clauses because the designated literal has the same value. -/
theorem pinned_subset_extendedSolutions {a : SignChoices s} {τ : ↥B → Bool}
    (hB : ∀ j, v j ∈ B) (h : (forcedPart s v a (pinned B τ A)).Nonempty) :
    pinned B τ (solutions F univ) ⊆ extendedSolutions F s a := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨hx', hforce⟩ := mem_filter.mp hx
  have hτ := (mem_filter.mp hx').2
  intro y hy
  obtain ⟨hy', hyτ⟩ := mem_filter.mp hy
  refine mem_inter.mpr ⟨hy', mem_solutions.mpr fun j _ ↦ ⟨v j, ?_⟩⟩
  have heq : y (v j) = x (v j) := congrFun (hyτ.trans hτ.symm) ⟨v j, hB j⟩
  have hi : v j ∈ sat (signedClauses s a j) x := (hforce j).symm ▸ mem_singleton_self _
  obtain ⟨hmem, htrue⟩ := mem_sat.mp hi
  exact mem_sat.mpr ⟨hmem, heq.trans htrue⟩

private theorem pinned_sub {τ : ↥B → Bool} (hA : A ⊆ solutions F univ) :
    pinned B τ A ⊆ solutions F univ :=
  (filter_subset _ _).trans hA

private theorem forcingMass_pinned_le {τ : ↥B → Bool} (hA : A ⊆ solutions F univ)
    (hB : ∀ j, v j ∈ B) (hτ : (pinned B τ (solutions F univ)).Nonempty)
    (a : SignChoices s) :
    forcingMass F s v a (pinned B τ A) ≤
      ((forcedPart s v a (pinned B τ A)).card : ℝ) / (pinned B τ (solutions F univ)).card := by
  unfold forcingMass
  rw [inter_eq_left.mpr (pinned_sub hA)]
  by_cases h : (forcedPart s v a (pinned B τ A)).Nonempty
  · have hsub := pinned_subset_extendedSolutions (F := F) hB h
    rw [ite_eq_left (hτ.mono hsub)]
    exact div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr (card_pos.mpr hτ))
      (Nat.cast_le.mpr (card_le_card hsub))
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp

private theorem sum_forcingMass_pinned_le {τ : ↥B → Bool}
    (hA : A ⊆ solutions F univ) (hv : ∀ j, v j ∈ (s j).val) (hB : ∀ j, v j ∈ B)
    (hτ : (pinned B τ (solutions F univ)).Nonempty) :
    (∑ a : SignChoices s, forcingMass F s v a (pinned B τ A)) ≤
      ((pinned B τ A).card : ℝ) / (pinned B τ (solutions F univ)).card := by
  apply le_trans (sum_le_sum fun a _ ↦ forcingMass_pinned_le hA hB hτ a)
  simp only [div_eq_mul_inv, ← sum_mul, sum_card_forcedPart hv, le_refl]

/-- Lemma 3.4, first inequality. The rightmost ratio is the conditional probability
of `A` under the base solution law, given the feasible pinning `τ`. -/
theorem averagingLiteralSigns_pinned {τ : ↥B → Bool}
    (hA : A ⊆ solutions F univ) (hv : ∀ j, v j ∈ (s j).val) (hB : ∀ j, v j ∈ B)
    (hτ : (pinned B τ (solutions F univ)).Nonempty) :
    (∑ a : SignChoices s, forcingMass F s v a (pinned B τ A)) / Fintype.card (SignChoices s) ≤
      ((2 : ℝ) ^ (k * r))⁻¹ *
        (((pinned B τ A).card : ℝ) / (pinned B τ (solutions F univ)).card) := by
  rw [card_signChoices, Nat.cast_pow, Nat.cast_ofNat, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (sum_forcingMass_pinned_le hA hv hB hτ) (by positivity)

private theorem forcingMass_sum_pinnings (F : Formula n m) (v : Fin r → Fin n)
    (a : SignChoices s) (A : Finset (Assignment n)) (B : Finset (Fin n)) :
    ∑ τ : ↥B → Bool, forcingMass F s v a (pinned B τ A) = forcingMass F s v a A := by
  have heq (τ : ↥B → Bool) :
      forcedPart s v a (pinned B τ A ∩ solutions F univ) =
        pinned B τ (forcedPart s v a (A ∩ solutions F univ)) := by
    ext x
    simp only [forcedPart, pinned, mem_filter, mem_inter]
    tauto
  by_cases h : (extendedSolutions F s a).Nonempty
  · simp only [forcingMass, ite_eq_left h, heq]
    simp only [div_eq_mul_inv, ← sum_mul]
    exact congrArg (· * ((extendedSolutions F s a).card : ℝ)⁻¹)
      (sum_card_fibers _ (fun x : Assignment n ↦ B.restrict x))
  · simp [forcingMass, h]

private theorem sum_forcingMass_pinned_le_one (τ : ↥B → Bool)
    (hA : A ⊆ solutions F univ) (hv : ∀ j, v j ∈ (s j).val) (hB : ∀ j, v j ∈ B) :
    (∑ a : SignChoices s, forcingMass F s v a (pinned B τ A)) ≤ 1 := by
  have hsub : pinned B τ A ⊆ pinned B τ (solutions F univ) := filter_subset_filter _ hA
  by_cases hτ : (pinned B τ (solutions F univ)).Nonempty
  · apply (sum_forcingMass_pinned_le hA hv hB hτ).trans
    exact (div_le_one (Nat.cast_pos.mpr (card_pos.mpr hτ))).mpr
      (Nat.cast_le.mpr (card_le_card hsub))
  · have hzero : pinned B τ A = ∅ :=
      not_nonempty_iff_eq_empty.mp fun h ↦ hτ (h.mono hsub)
    simp [hzero, forcingMass, forcedPart]

/-- Lemma 3.4, second inequality. The quotient on the right represents
`2^(|B| - kr)`, including when the exponent is negative. -/
theorem averagingLiteralSigns (hA : A ⊆ solutions F univ)
    (hv : ∀ j, v j ∈ (s j).val) (hB : ∀ j, v j ∈ B) :
    (∑ a : SignChoices s, forcingMass F s v a A) / Fintype.card (SignChoices s) ≤
      (2 : ℝ) ^ B.card / 2 ^ (k * r) := by
  rw [card_signChoices, Nat.cast_pow, Nat.cast_ofNat]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ = ∑ a : SignChoices s, ∑ τ : ↥B → Bool, forcingMass F s v a (pinned B τ A) :=
      sum_congr rfl fun a _ ↦ (forcingMass_sum_pinnings F v a A B).symm
    _ = ∑ τ : ↥B → Bool, ∑ a : SignChoices s, forcingMass F s v a (pinned B τ A) := sum_comm
    _ ≤ ∑ _τ : ↥B → Bool, (1 : ℝ) :=
      sum_le_sum fun τ _ ↦ sum_forcingMass_pinned_le_one τ hA hv hB
    _ = _ := by simp

/-- A pinning with positive base mass and a genuinely sign-dependent forcing event.
The two clauses use the same binary scope. -/
theorem forcingMass_witness :
    ∃ (F : Formula 2 1) (s : Fin 1 → Scope 2 2) (v : Fin 1 → Fin 2)
      (B : Finset (Fin 2)) (τ : ↥B → Bool) (A : Finset (Assignment 2))
      (a b : SignChoices s),
      A ⊆ solutions F univ ∧ (∀ j, v j ∈ (s j).val) ∧ (∀ j, v j ∈ B) ∧
      (pinned B τ (solutions F univ)).Nonempty ∧
      forcingMass F s v a (pinned B τ A) = 1 / 3 ∧ forcingMass F s v b A = 0 := by
  let F : Formula 2 1 := fun _ ↦ ⟨univ, fun _ ↦ true⟩
  let s : Fin 1 → Scope 2 2 := fun _ ↦ ⟨univ, by simp⟩
  let v : Fin 1 → Fin 2 := fun _ ↦ 0
  let B : Finset (Fin 2) := {0}
  let τ : ↥B → Bool := fun _ ↦ true
  let A : Finset (Assignment 2) := {fun i ↦ decide (i = 0)}
  let a : SignChoices s := fun _ _ ↦ true
  let b : SignChoices s := fun _ _ ↦ false
  refine ⟨F, s, v, B, τ, A, a, b, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +revert
  · simp [s]
  · simp [v, B]
  · decide +revert
  · have hcard : (extendedSolutions F s a).card = 3 := by decide +revert
    have hnum : (forcedPart s v a (pinned B τ A ∩ solutions F univ)).card = 1 := by
      decide +revert
    have hn := card_pos.mp (show 0 < (extendedSolutions F s a).card by omega)
    rw [forcingMass, ite_eq_left hn, hcard, hnum]
    norm_num
  · have hnum : forcedPart s v b (A ∩ solutions F univ) = ∅ := by decide +revert
    rw [forcingMass, hnum]
    simp

end

end Papers.arxiv_2611_05981
