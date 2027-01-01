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

public import Papers.arxiv_2611_05981.RepairView
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators

/-!
# Stationarity of the retagged sample

Lift each proposal to the involution on draws and initial assignments.
After averaging over the latter, the endpoint sample has the same law as
the initial one. Changing signs in a fixed mask makes each average term
independent of the starting assignment.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset Augmentation ConnectEvents Spread Escape

variable {n k l : ℕ} (hkn : k ≤ n) (a : Assignment n)
  (H : Multiset (RandomClause n k) → Prop)

private noncomputable def viewRate (z : Assignment n) (t : ℕ)
    (S : Multiset (RandomClause n k)) : ℝ :=
  scheduleRate fun us : Schedule n t ↦ H (view a z (endpoint z us S) S)

private theorem view_symmetry (z : Assignment n) (l t : ℕ) :
    fixedMass (clauseWeight hkn) (viewRate a H z t) l =
      fixedMass (clauseWeight hkn) (viewRate a H a t) l := by
  let b := shift a z
  have hb : shift b z = a := by
    funext i
    simp [b, shift]
  have he (d : FormulaDraw n k l) :
      viewRate a H z t (bag d) = viewRate a H (shift b z) t (bag (shiftDraw b d)) := by
    unfold viewRate
    apply congrArg scheduleRate
    funext us
    rw [shift_endpoint, view_shift]
  rw [fixedMass_draw, fixedMass_draw]
  refine Fintype.sum_equiv (shiftDraw_involutive b).toPerm _ _ fun d ↦ ?_
  rw [he, hb]
  rfl

open scoped Classical in
private noncomputable def viewAt (p : FormulaDraw n k l × Assignment n)
    (us : List (Fin n × Bool)) : ℝ :=
  if H (view a p.2 (glauberWalk (mask p.1 p.2) p.2 us) (bag p.1)) then 1 else 0

private theorem view_schedule (l : ℕ) (us : List (Fin n × Bool)) :
    (∑ p : FormulaDraw n k l × Assignment n, drawMass hkn p.1 * viewAt a H p us) =
      ∑ p : FormulaDraw n k l × Assignment n, drawMass hkn p.1 * viewAt a H p [] := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    let e := (liftProposal_involutive (k := k) (m := l) u).toPerm
    rw [← ih]
    apply Fintype.sum_equiv e
    rintro ⟨d, z⟩
    let y := glauberStep (mask d z) z u
    have hy : SolvesMask (mask d z) y := glauberStep_solves (solvesMask_start d z) u
    change drawMass hkn d * viewAt a H (d, z) (u :: us) =
      drawMass hkn (resign d z y) * viewAt a H (resign d z y, y) us
    classical
    simp only [drawMass, viewAt, resign_mask d z y hy, view_resign a z y _ d hy,
      glauberWalk, List.foldl_cons]
    rfl

private theorem view_average (hn : 0 < n) (l t : ℕ) :
    (∑ z, fixedMass (clauseWeight hkn) (viewRate a H z t) l) =
      ∑ p : FormulaDraw n k l × Assignment n, drawMass hkn p.1 * viewAt a H p [] := by
  have he (d : FormulaDraw n k l) (z : Assignment n) :
      drawMass hkn d * viewRate a H z t (bag d) =
        (∑ us : Schedule n t, drawMass hkn d * viewAt a H (d, z) (List.ofFn us)) /
          Fintype.card (Schedule n t) := by
    have hs (c : RandomClause n k) : c ∈ bag d ↔ ∃ j ∈ univ, d j = c := by
      simp [bag, Multiset.mem_sum, eq_comm]
    rw [viewRate, scheduleRate, ← mul_div_assoc, mul_sum]
    congr 1
    refine sum_congr rfl fun us _ ↦ ?_
    have hend : endpoint z us (bag d) = glauberWalk (mask d z) z (List.ofFn us) := by
      rw [endpoint, multisetStep_eq hs, submask_univ, glauberWalk]
    classical
    simp only [viewAt, hend]
  simp only [fixedMass_draw]
  rw [sum_comm, ← Fintype.sum_prod_type' (fun d z ↦
    drawMass hkn d * viewRate a H z t (bag d))]
  simp only [he, ← sum_div]
  rw [sum_comm]
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hp : 0 < (Fintype.card (Schedule n t) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  simp only [view_schedule, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hp.ne']

private theorem fixed_view (hn : 0 < n) (l t : ℕ) [DecidablePred H] :
    fixedMass (clauseWeight hkn) (viewRate a H a t) l =
      fixedMass (clauseWeight hkn) (fun S ↦ if H S then 1 else 0) l := by
  have he := (view_average hkn a H hn l t).trans (view_average hkn a H hn l 0).symm
  have hsym (s : ℕ) : (∑ z, fixedMass (clauseWeight hkn) (viewRate a H z s) l) =
      Fintype.card (Assignment n) * fixedMass (clauseWeight hkn) (viewRate a H a s) l := by
    rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
    exact sum_congr rfl fun z _ ↦ view_symmetry hkn a H z l s
  have hp : 0 < (Fintype.card (Assignment n) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [hsym, hsym] at he
  rw [mul_left_cancel₀ hp.ne' he]
  have hh : viewRate a H a 0 = fun S ↦ if H S then 1 else 0 := by
    funext S
    simp [viewRate, scheduleRate, endpoint, Schedule]
  rw [hh]

/-- Retagging every clause relative to the initial assignment after any
fixed number of updates restores the original Poisson sample law. -/
theorem poisson_view (hn : 0 < n) (hkn : k ≤ n) (m t : ℕ) (z : Assignment n)
    (H : Multiset (RandomClause n k) → Prop) [DecidablePred H] :
    poissonMass (clauseWeight hkn) (fun S ↦
        scheduleRate (fun us : Schedule n t ↦ H (view z z (endpoint z us S) S))) m =
      poissonMass (clauseWeight hkn) (fun S ↦ if H S then 1 else 0) m := by
  unfold poissonMass
  exact tsum_congr fun l ↦ congrArg (_ * ·) (fixed_view hkn z H hn l t)

end

end Papers.arxiv_2611_05981.LocalRepair
