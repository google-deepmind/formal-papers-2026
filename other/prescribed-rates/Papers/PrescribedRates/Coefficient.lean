/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Three distances at prescribed rates (v1, December 2026).
   Ryan Duff, research direction. OpenAI Codex developed the arguments, proofs and text.
   https://github.com/flyryan/three-body-lean/releases/tag/prescribed-rates-v1
   Source text under CC BY 4.0 where applicable, without warranties.
   https://creativecommons.org/licenses/by/4.0/
   Changes: Lean 4 formalization, including adaptation of the companion proof
   in flyryan/three-body-lean at 8f22ebf4. See README.md. No endorsement implied.
-/

public import Papers.PrescribedRates.Equations

/-!
# The signed coefficient in equation (2)

Only the value of the alternating product survives in the first nonvanishing
derivative of its product with the transverse force coefficient.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace Papers.PrescribedRates.Space.Sides

variable {f g : Trace} {n : ℕ}

lemma Rate.at_zero (h : Rate f g) (m : ℕ) :
    iteratedDeriv (m + 1) f 0 = iteratedDeriv m g 0 := by
  rw [iteratedDeriv_succ']
  exact h.eq.iteratedDeriv_eq m

lemma add_at_zero (hf : Regular n f) (hg : Regular n g) :
    iteratedDeriv n (fun t => f t + g t) 0 = iteratedDeriv n f 0 + iteratedDeriv n g 0 := by
  induction n generalizing f g with
  | zero => simp
  | succ n ih =>
    have h : Rate (fun t => f t + g t) (fun t => deriv f t + deriv g t) := by
      filter_upwards [hf.diff, hg.diff] with t a b
      exact a.hasDerivAt.add b.hasDerivAt
    rw [h.at_zero, ih hf.shift hg.shift, iteratedDeriv_succ', iteratedDeriv_succ']

lemma sub_at_zero (hf : Regular n f) (hg : Regular n g) :
    iteratedDeriv n (fun t => f t - g t) 0 = iteratedDeriv n f 0 - iteratedDeriv n g 0 := by
  rw [eq_sub_iff_add_eq, ← add_at_zero (hf.same.sub hg.same).left hg]
  simp

lemma twice_at_zero (hf : Regular n f) :
    iteratedDeriv n (fun t => 2 * f t) 0 = 2 * iteratedDeriv n f 0 := by
  simpa only [two_mul] using add_at_zero hf hf

lemma product_at_zero (hf : Regular n f) (hg : Regular n g)
    (hv : ∀ m < n, Same m f (fun _ => 0)) :
    iteratedDeriv n (fun t => f t * g t) 0 = iteratedDeriv n f 0 * g 0 := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have h : Rate (fun t => f t * g t)
        (fun t => deriv f t * g t + f t * deriv g t) := by
      filter_upwards [hf.diff, hg.diff] with t a b
      exact a.hasDerivAt.mul b.hasDerivAt
    have hz : ∀ m < n, Same m (deriv f) (fun _ => 0) := by
      intro m hm
      exact (hv (m + 1) (Nat.succ_lt_succ hm)).next
        (hf.diff.mono fun _ a => a.hasDerivAt)
        (Eventually.of_forall fun t => hasDerivAt_const t 0)
    have e := (hf.shift.same.mul (hg.lower (Nat.le_succ _)).same).add
      ((hv n (Nat.lt_succ_self _)).mul hg.shift.same)
    rw [h.at_zero, e.jets n le_rfl, iteratedDeriv_succ']
    simpa only [zero_mul, add_zero] using ih hf.shift (hg.lower (Nat.le_succ _)) hz

/-- Equation (2) on the first edge. The hypothesis on the three lengths
only refers to orders strictly below n, including the empty case n = 0. -/
theorem coefficient {T i j k : ℝ} {p q : Shape} (P : Dynamics T i j k p) (Q : Dynamics T i j k q)
    (h : Rows 0 p q) (he : ∀ m < n, EqualLengths m p) :
    Three (n + 2) p q ∧
      iteratedDeriv (n + 3) p.a.s 0 - iteratedDeriv (n + 3) q.a.s 0 =
        -2 * iteratedDeriv n (across i p.b p.c) 0 * (p.d 0 - q.d 0) := by
  have hr : Rows n p q := by
    cases n with
    | zero => exact h
    | succ m => exact hold P Q h (he m (Nat.lt_succ_self _))
  have e := extend P Q hr
  refine ⟨e, ?_⟩
  have forces' := columns P.first Q.first P.second.pos P.third.pos e.a.drop e.b.drop e.c.drop
  have hw := powers hr.a hr.b hr.c
    (main_coeff T i hr.a.s hr.c.s P.first.pos P.third.pos)
    (cross_coeff i hr.b.s hr.c.s P.second.pos P.third.pos)
  have hb := cross_coeff i hr.b.s hr.c.s P.second.pos P.third.pos
  have hp := P.regular (n + 2)
  have hq := Q.regular (n + 2)
  have hd := (P.regular n).2.left
  have hl := (Q.regular n).2.left
  have z : ∀ m < n, Same m (across i p.b p.c) (fun _ => 0) :=
    fun m hm => zero_cross i (he m hm).bc P.second.pos
  have z' : ∀ m < n, Same m (across i q.b q.c) (fun _ => 0) :=
    fun m hm => (hb.symm.lower hm.le).trans (z m hm)
  rw [P.first.size.at_zero, Q.first.size.at_zero, twice_at_zero hp.1.a.h.left,
    twice_at_zero hq.1.a.h.left, P.first.slope.at_zero, Q.first.slope.at_zero,
    add_at_zero hp.1.a.v.drop.left forces'.left, add_at_zero hq.1.a.v.drop.left forces'.right,
    forces'.jets _ le_rfl, P.first.speed.at_zero, Q.first.speed.at_zero,
    sub_at_zero hw.left (hb.left.same.mul hd.same).left,
    sub_at_zero hw.right (hb.right.same.mul hl.same).left,
    product_at_zero hb.left hd z, product_at_zero hb.right hl z',
    hw.jets _ le_rfl, hb.jets _ le_rfl]
  ring

end Papers.PrescribedRates.Space.Sides
end
end
