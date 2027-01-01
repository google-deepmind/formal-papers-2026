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

public import Papers.arxiv_2611_05981.EscapeStatic

/-!
# Sign symmetry of the short-walk probability

For Lemma 7.9, translate the initial state and every clause sign by a fixed
Boolean vector. The set of retained indices and all legal moves are unchanged.
The two walks therefore have identical displacement for each proposal sequence.
-/

namespace Papers.arxiv_2611_05981.Escape

public section

open Finset Augmentation ConnectEvents Spread BooleanFunction

variable {n k m t D : ℕ} {ρ η : ℝ}

/-- Flip the coordinates in the Boolean mask. -/
@[expose] def shift (a x : Assignment n) : Assignment n := fun i ↦ a i ^^ x i

/-- Change all literal signs according to a Boolean mask. -/
@[expose] def shiftDraw (a : Assignment n) (d : FormulaDraw n k m) : FormulaDraw n k m :=
  fun j ↦ ⟨(d j).1, fun i ↦ a i ^^ (d j).2 i⟩

theorem shiftDraw_involutive (a : Assignment n) :
    Function.Involutive (shiftDraw (k := k) (m := m) a) := by
  intro d
  funext j
  simp [shiftDraw]

private theorem shift_flip (a x : Assignment n) (i : Fin n) :
    flipCoord i (shift a x) = shift a (flipCoord i x) := by
  funext j
  by_cases h : j = i <;> simp [shift, flipCoord_apply, h]

theorem shift_sat (a x : Assignment n) (d : FormulaDraw n k m) (j : Fin m) :
    sat (drawClause (shiftDraw a d j)) (shift a x) = sat (drawClause (d j)) x := by
  refine filter_congr fun i hi ↦ ?_
  change i ∈ (d j).1.val at hi
  simp [shiftDraw, shift, drawClause, hi]

private theorem bag_forall (d : FormulaDraw n k m) (Q : RandomClause n k → Prop) :
    (∀ c ∈ bag d, Q c) ↔ ∀ j, Q (d j) := by
  simp [bag, Multiset.mem_sum]

private theorem shift_step (a z x : Assignment n) (d : FormulaDraw n k m) (u : Fin n × Bool) :
    multisetStep (bag (shiftDraw a d)) (shift a z) (shift a x) u =
      shift a (multisetStep (bag d) z x u) := by
  simp only [multisetStep, bag_forall, shift_flip, shift_sat, apply_ite (shift a)]

theorem shift_endpoint (a z : Assignment n) (d : FormulaDraw n k m)
    (us : Schedule n t) :
    endpoint (shift a z) us (bag (shiftDraw a d)) = shift a (endpoint z us (bag d)) := by
  have aux (l : List (Fin n × Bool)) (x : Assignment n) :
      l.foldl (multisetStep (bag (shiftDraw a d)) (shift a z)) (shift a x) =
        shift a (l.foldl (multisetStep (bag d) z) x) := by
    induction l generalizing x with
    | nil => rfl
    | cons u l ih => rw [List.foldl_cons, shift_step, List.foldl_cons, ih]
  exact aux _ _

private theorem shift_dist (a x y : Assignment n) :
    hammingDist (shift a x) (shift a y) = hammingDist x y := by
  simp [hammingDist, shift]

private theorem shift_short (a x : Assignment n) (d : FormulaDraw n k m) :
    shortRate t k D ρ η x (bag d) =
      shortRate t k D ρ η (shift a x) (bag (shiftDraw a d)) := by
  unfold shortRate
  apply congrArg scheduleRate
  funext us
  apply propext
  rw [tree_bag_iff, tree_bag_iff, shift_endpoint, shift_dist]
  exact and_congr_left fun _ ↦ LocalTreeStructure.congr (fun _ ↦ rfl)

/-- The probability of a short displacement together with the local tree
condition is independent of the starting assignment, even before averaging
over the Poisson number of clauses. -/
theorem short_fixed_symmetry (hkn : k ≤ n) (m : ℕ) (x y : Assignment n) :
    fixedMass (clauseWeight hkn) (shortRate t k D ρ η x) m =
      fixedMass (clauseWeight hkn) (shortRate t k D ρ η y) m := by
  let a := shift y x
  have ha : shift a x = y := by
    funext i
    simp [a, shift]
  rw [fixedMass_draw, fixedMass_draw]
  refine Fintype.sum_equiv (shiftDraw_involutive a).toPerm _ _ fun d ↦ ?_
  rw [shift_short a, ha]
  rfl

/-- Sign symmetry in Lemma 7.9, with no hypothesis on a set of good states. -/
theorem short_symmetry (hkn : k ≤ n) (m : ℕ) (x y : Assignment n) :
    poissonMass (clauseWeight hkn) (shortRate t k D ρ η x) m =
      poissonMass (clauseWeight hkn) (shortRate t k D ρ η y) m := by
  unfold poissonMass
  exact tsum_congr fun j ↦ congrArg (_ * ·) (short_fixed_symmetry hkn j x y)

end

end Papers.arxiv_2611_05981.Escape
