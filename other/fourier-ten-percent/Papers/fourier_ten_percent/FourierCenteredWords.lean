/-
Copyright (c) 2026 Muhammad Nadir Shah Khan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Muhammad Nadir Shah Khan
-/
module

/- Source paper attribution (adapted work):
Adapted from Muhammad Nadir Shah Khan's “A Lean-verified norm limit for a random
principal Fourier submatrix” (CC BY 4.0). The proof code is licensed under Apache 2.0.
Source: https://claude.ai/artifact/CGCA72AQ9DErRmjm2F6Jqw
Source license: https://creativecommons.org/licenses/by/4.0/
-/

public import Mathlib.Data.List.Chain
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Tactic.Bound
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Expand projection words into alternating centered words with an explicit
coefficient bound, uniformly across models with the same marginal weights. -/

namespace Papers.fourier_ten_percent

public section

namespace FourierCenteredWords

variable {S J : Type*} [DecidableEq S] [DecidableEq J]
/-- A letter consisting of a basis index and a color within that basis. -/
abbrev Label (S J : Type*) := S × J
/-- A real coefficient paired with a word in the basis and color labels. -/
abbrev Term (S J : Type*) := ℝ × List (Label S J)

/-- Adjacent letters of the word belong to different bases. -/
@[expose]
def Reduced (w : List (Label S J)) := w.IsChain (fun i j => i.1 ≠ j.1)

/-- The two terms obtained by adjoining one label to the front of a reduced word. -/
def leading (α : Label S J → ℝ) (i : Label S J) :
    List (Label S J) → Term S J × Term S J
  | [] => ((1,[i]),(α i,[]))
  | j::w => if i.1 = j.1 then
      let a := (if i = j then 1 else 0)-α j
      ((a,i::w),(a*α i,w))
    else ((1,i::j::w),(α i,j::w))

private def scaled (c : ℝ) (t : Term S J) : Term S J := (c*t.1,t.2)

private def expand (α : Label S J → ℝ) (i : Label S J) (t : Term S J) : List (Term S J) :=
  [scaled t.1 (leading α i t.2).1, scaled t.1 (leading α i t.2).2]

/-- Expand a word into real multiples of reduced words by adjoining its labels from the right. -/
def reduction (α : Label S J → ℝ) : List (Label S J) → List (Term S J)
  | [] => [(1,[])]
  | i::w => (reduction α w).flatMap (expand α i)

private theorem leading_reduced (α : Label S J → ℝ) (i : Label S J) (w : List (Label S J))
    (h : Reduced w) : Reduced (leading α i w).1.2 ∧ Reduced (leading α i w).2.2 := by
  cases w with
  | nil => simp [leading,Reduced]
  | cons j w =>
    unfold leading
    by_cases eq : i.1 = j.1
    · simp only [ite_eq_left eq]
      cases w with
      | nil => simp [Reduced]
      | cons a w =>
        change Reduced (i::a::w) ∧ Reduced (a::w)
        rw [Reduced,List.isChain_cons_cons]
        obtain ⟨hja,ht⟩ := List.isChain_cons_cons.mp h
        exact ⟨⟨eq ▸ hja,ht⟩,ht⟩
    · simp only [ite_eq_right eq]
      exact ⟨List.isChain_cons_cons.mpr ⟨eq,h⟩,h⟩

private theorem leading_length (α : Label S J → ℝ) (i : Label S J) (w : List (Label S J)) :
    (leading α i w).1.2.length ≤ w.length+1 ∧ (leading α i w).2.2.length ≤ w.length+1 := by
  cases w with
  | nil => simp [leading]
  | cons j w =>
    by_cases eq : i.1 = j.1
    · simp [leading,eq]
      omega
    · simp [leading,eq]

private theorem leading_cap (α : Label S J → ℝ) (hα : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1)
    (i : Label S J) (w : List (Label S J)) :
    |(leading α i w).1.1| ≤ 1 ∧ |(leading α i w).2.1| ≤ 1 := by
  cases w with
  | nil => simp [leading,abs_of_nonneg (hα i).1,(hα i).2]
  | cons j w =>
    unfold leading
    by_cases eq : i.1 = j.1
    · simp only [ite_eq_left eq]
      let t : ℝ := if i = j then 1 else 0
      have ht : 0 ≤ t ∧ t ≤ 1 := by dsimp [t]; split <;> norm_num
      have htc : |t-α j| ≤ 1 := abs_le.mpr ⟨by linarith [(hα j).2],by linarith [(hα j).1]⟩
      exact ⟨htc,by
        rw [abs_mul,abs_of_nonneg (hα i).1]
        exact (mul_le_mul htc (hα i).2 (hα i).1 zero_le_one).trans_eq (one_mul _)⟩
    · simp [ite_eq_right eq,abs_of_nonneg (hα i).1,(hα i).2]

/-- Every term is alternating and has degree at most the input degree. -/
theorem reduction_reduced (α : Label S J → ℝ) (w : List (Label S J)) :
    ∀ t ∈ reduction α w, Reduced t.2 ∧ t.2.length ≤ w.length := by
  induction w with
  | nil => simp [reduction,Reduced]
  | cons i w ih =>
    intro t ht
    obtain ⟨q,hq,ht⟩ := List.mem_flatMap.mp ht
    have h := ih q hq
    have hr := leading_reduced α i q.2 h.1
    have hl := leading_length α i q.2
    simp only [expand, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact ⟨hr.1, hl.1.trans (Nat.add_le_add_right h.2 1)⟩
    · exact ⟨hr.2, hl.2.trans (Nat.add_le_add_right h.2 1)⟩

/-- Sum of the absolute values of the coefficients of a list of terms. -/
@[expose]
def mass (ts : List (Term S J)) : ℝ := (ts.map fun t => |t.1|).sum

private theorem mass_expand (α : Label S J → ℝ) (hα : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1)
    (i : Label S J) (ts : List (Term S J)) :
    mass (ts.flatMap (expand α i)) ≤ 2*mass ts := by
  induction ts with
  | nil => simp [mass]
  | cons t ts ih =>
    have hc := leading_cap α hα i t.2
    have cap₁ := mul_le_mul_of_nonneg_left hc.1 (abs_nonneg t.1)
    have cap₂ := mul_le_mul_of_nonneg_left hc.2 (abs_nonneg t.1)
    simp only [List.flatMap_cons,mass,List.map_append,List.sum_append,expand,scaled,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,abs_mul,mul_one] at *
    linarith

/-- The sum of absolute coefficients is at most 2 to the input degree. -/
theorem reduction_mass (α : Label S J → ℝ) (hα : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1)
    (w : List (Label S J)) : mass (reduction α w) ≤ 2^w.length := by
  induction w with
  | nil => simp [mass,reduction]
  | cons i w ih =>
    calc
      _ ≤ 2*mass (reduction α w) := mass_expand α hα i _
      _ ≤ 2*2^w.length := mul_le_mul_of_nonneg_left ih zero_le_two
      _ = _ := by simp [pow_succ,mul_comm]

section Evaluation

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- Subtract the scalar mean of a labeled projection from that projection. -/
@[expose]
def centered (α : Label S J → ℝ) (P : Label S J → A) (i : Label S J) :=
  P i - α i • 1

/-- Sum the actions of the words with their real coefficients. -/
@[expose]
def evaluate {M : Type*} [AddCommMonoid M] [Module ℝ M] (action : List (Label S J) → M)
    (ts : List (Term S J)) : M :=
  (ts.map fun t => t.1 • action t.2).sum

omit [DecidableEq S] [DecidableEq J] in
private theorem centered_split (α : Label S J → ℝ) (P : Label S J → A) (i : Label S J) :
    centered α P i + α i • 1 = P i := sub_add_cancel _ _

omit [DecidableEq S] [DecidableEq J] in
private theorem centered_mul_split (α : Label S J → ℝ) (P : Label S J → A)
    (i : Label S J) (v : A) : centered α P i*v + α i • v = P i*v := by
  calc
    _ = (centered α P i + α i • (1 : A))*v := by rw [add_mul,smul_mul_assoc,one_mul]
    _ = _ := by rw [centered_split]

omit [DecidableEq S] [DecidableEq J] in
private theorem evaluate_append (f : List (Label S J) → A) (l r : List (Term S J)) :
    evaluate f (l++r) = evaluate f l + evaluate f r := by
  simp [evaluate,List.map_append,List.sum_append]

private theorem evaluate_expand (α : Label S J → ℝ) (P : Label S J → A)
    (orthogonal : ∀ i j, i.1 = j.1 → P i * P j = (if i = j then 1 else 0 : ℝ) • P i)
    (i : Label S J) (t : Term S J) :
    evaluate (fun w => (w.map (centered α P)).prod) (expand α i t) =
      P i * (t.1 • (t.2.map (centered α P)).prod) := by
  rcases t with ⟨c,w⟩
  cases w with
  | nil =>
    simp only [evaluate,expand,scaled,leading,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,List.sum_cons,List.sum_nil,add_zero,mul_one]
    rw [mul_smul_comm, mul_one, ← smul_smul, ← smul_add, centered_split]
  | cons j w =>
    by_cases eq : i.1 = j.1
    · have hc : P i * centered α P j = ((if i = j then 1 else 0 : ℝ)-α j) • P i := by
        rw [centered,mul_sub,mul_smul_comm,mul_one,orthogonal _ _ eq,sub_smul]
      simp only [evaluate,expand,scaled,leading,ite_eq_left eq,List.map_cons,List.map_nil,
        List.prod_cons,List.sum_cons,List.sum_nil,add_zero]
      rw [mul_smul_comm,← mul_assoc (P i) (centered α P j),hc,smul_mul_assoc]
      let a := (if i = j then 1 else 0 : ℝ)-α j
      change (c*a) • (centered α P i*(w.map (centered α P)).prod) +
        (c*(a*α i)) • (w.map (centered α P)).prod = c • (a • (P i*(w.map (centered α P)).prod))
      rw [← mul_assoc c a,← smul_smul (c*a),← smul_add,centered_mul_split,smul_smul]
    · simp only [evaluate,expand,scaled,leading,ite_eq_right eq,List.map_cons,List.map_nil,
        List.prod_cons,List.sum_cons,List.sum_nil,add_zero,mul_one]
      rw [mul_smul_comm,← smul_smul,← smul_add,centered_mul_split]

/-- The expansion is an exact identity in any real algebra carrying the
colored projection relations. No probabilistic assumptions enter this step. -/
theorem reduction_evaluates (α : Label S J → ℝ) (P : Label S J → A)
    (orthogonal : ∀ i j, i.1 = j.1 → P i * P j = (if i = j then 1 else 0 : ℝ) • P i)
    (w : List (Label S J)) :
    evaluate (fun xs => (xs.map (centered α P)).prod) (reduction α w) = (w.map P).prod := by
  let evaluateCentered := fun xs : List (Term S J) =>
    evaluate (fun xs => (xs.map (centered α P)).prod) xs
  have step (i : Label S J) (ts : List (Term S J)) :
      evaluateCentered (ts.flatMap (expand α i)) = P i * evaluateCentered ts := by
    induction ts with
    | nil => simp [evaluateCentered,evaluate]
    | cons t ts ih =>
      rw [List.flatMap_cons]
      rw [show evaluateCentered (expand α i t ++ ts.flatMap (expand α i)) =
        evaluateCentered (expand α i t) + evaluateCentered (ts.flatMap (expand α i)) from
          evaluate_append _ _ _]
      rw [ih]
      unfold evaluateCentered
      rw [evaluate_expand α P orthogonal]
      rw [← mul_add]
      rfl
  induction w with
  | nil => simp [evaluate,reduction]
  | cons i w ih =>
    exact (step i (reduction α w)).trans (congrArg (P i * ·) ih)

end Evaluation


section ErrorTransfer

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]

omit [DecidableEq S] [DecidableEq J] in
private theorem weighted_error (f g : List (Label S J) → M) (ε : ℝ)
    (ts : List (Term S J)) (h : ∀ t ∈ ts, ‖f t.2 - g t.2‖ ≤ ε) :
    ‖evaluate f ts - evaluate g ts‖ ≤ mass ts * ε := by
  induction ts with
  | nil => simp [evaluate,mass]
  | cons t ts ih =>
    change ‖t.1 • f t.2 + evaluate f ts - (t.1 • g t.2 + evaluate g ts)‖ ≤
      (|t.1| + mass ts)*ε
    rw [add_sub_add_comm,← smul_sub,add_mul]
    apply (norm_add_le _ _).trans
    gcongr
    · rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (h t (List.mem_cons_self)) (abs_nonneg _)
    · exact ih (fun u hu => h u (List.mem_cons_of_mem _ hu))

omit [DecidableEq S] [DecidableEq J] in
theorem map_evaluate {A : Type*} [AddCommGroup A] [Module ℝ A]
    (L : A →ₗ[ℝ] M) (f : List (Label S J) → A) (ts : List (Term S J)) :
    L (evaluate f ts) = evaluate (fun w => L (f w)) ts := by
  induction ts with
  | nil => simp [evaluate]
  | cons t ts ih =>
    change L (t.1 • f t.2 + evaluate f ts) = t.1 • L (f t.2) + _
    rw [map_add,map_smul,ih]
    rfl

/-- An estimate uniform over the reduced words of length at most k gives an
error at most 2^k·ε for the corresponding uncentered word. In particular the
lemma applies to any block of a matrix-valued expectation. -/
theorem reduction_error {A B : Type*} [Ring A] [Ring B] [Algebra ℝ A] [Algebra ℝ B]
    (α : Label S J → ℝ) (hα : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1)
    (P : Label S J → A) (Q : Label S J → B)
    (hP : ∀ i j, i.1 = j.1 → P i * P j = (if i = j then 1 else 0 : ℝ) • P i)
    (hQ : ∀ i j, i.1 = j.1 → Q i * Q j = (if i = j then 1 else 0 : ℝ) • Q i)
    (L : A →ₗ[ℝ] M) (R : B →ₗ[ℝ] M) (w : List (Label S J)) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ v, Reduced v → v.length ≤ w.length →
      ‖L ((v.map (centered α P)).prod) - R ((v.map (centered α Q)).prod)‖ ≤ ε) :
    ‖L ((w.map P).prod)-R ((w.map Q).prod)‖ ≤ 2^w.length*ε := by
  rw [← reduction_evaluates α P hP, ← reduction_evaluates α Q hQ, map_evaluate,map_evaluate]
  refine (weighted_error _ _ ε _ fun t ht => ?_).trans
    (mul_le_mul_of_nonneg_right (reduction_mass α hα w) hε)
  obtain ⟨hr,hl⟩ := reduction_reduced α w t ht
  exact h t.2 hr hl

end ErrorTransfer

end FourierCenteredWords

end

end Papers.fourier_ten_percent
