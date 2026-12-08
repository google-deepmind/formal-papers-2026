/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.Target
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic

public section

noncomputable section
open Polynomial Matrix
open scoped BigOperators

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard] [Subsingleton Letter]

theorem unary_word_eq (w : Word) : w = List.replicate w.length (0 : Letter) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.length_cons, List.replicate_succ, ← ih, Subsingleton.elim a 0]

theorem unary_incidence_eq_length (σ : Substitution) (i j : Letter) :
    incidence σ i j = ((σ 0).length : ℤ) := by
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, incidence_eq_count]
  conv_lhs => rw [unary_word_eq (σ 0)]
  simp

theorem unary_expansion_eq_length (σ : Substitution) (β : ℝ) (hP : IsIrreduciblePisot σ β) :
    β = ((σ 0).length : ℝ) := by
  let k := (σ 0).length
  have hm : (incidence σ).map (Int.castRingHom ℚ) = Matrix.diagonal (fun _ : Letter =>
      (k : ℚ)) := by
    ext i j
    rw [Subsingleton.elim j i, Matrix.diagonal_apply_eq, Matrix.map_apply,
        unary_incidence_eq_length]
    simp [k]
  have hchar : rationalCharpoly σ = X - C (k : ℚ) := by
    rw [rationalCharpoly, hm, Matrix.charpoly_diagonal]
    exact Fintype.prod_eq_single (0 : Letter) (fun i hi => (hi (Subsingleton.elim _ _)).elim)
  have hroot := hP.2.2.1
  rw [hchar] at hroot
  have hb : (β : ℂ) = (k : ℂ) := sub_eq_zero.mp (by simpa using hroot)
  exact_mod_cast hb

theorem unary_legal_row (σ : Substitution) (hg : 2 ≤ (σ 0).length) : Nonempty (Subshift σ) := by
  let k := (σ 0).length
  have hg' : 2 ≤ k := hg
  have hlen (w : Word) : (substitute σ w).length = w.length * k := by
    induction w with
    | nil => simp [substitute]
    | cons a w ih =>
      change ((σ a) ++ substitute σ w).length = (w.length + 1) * k
      rw [List.length_append, ih, Subsingleton.elim a 0, Nat.add_mul, Nat.one_mul, Nat.add_comm]
  have hgrows (n : ℕ) : n+1 ≤ (iterWord σ n [0]).length := by
    induction n with
    | zero => simp [iterWord]
    | succ n ih =>
      rw [iterWord, hlen]
      nlinarith
  let x : ℤ → Letter := fun _ => 0
  refine ⟨⟨x, fun l n => ?_⟩⟩
  let W := iterWord σ n [0]
  have hW : n ≤ W.length := (Nat.le_succ n).trans (hgrows n)
  have hblock : block x l n = List.replicate n 0 := by
    rw [unary_word_eq (block x l n)]
    simp [block]
  have ht : W.take n = block x l n := by
    rw [unary_word_eq (W.take n), hblock, List.length_take, Nat.min_eq_left hW]
  refine ⟨n, 0, [], W.drop n, ?_⟩
  simpa only [List.nil_append, ← ht] using (List.take_append_drop n W).symm

theorem unary_length_one_is_perron (σ : Substitution) (β : ℝ)
    (hP : IsIrreduciblePisot σ β) : IsPerronLength σ β (fun _ => 1) := by
  refine ⟨fun _ => zero_lt_one, fun j => ?_⟩
  rw [Fintype.sum_eq_single (0 : Letter) (fun i hi => (hi (Subsingleton.elim _ _)).elim),
    unary_incidence_eq_length, unary_expansion_eq_length σ β hP]
  simp

end Papers.pisot.Pisot.Native
