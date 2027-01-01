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

public import Papers.arxiv_2611_05981.LocalTuple

/-!
# An experiment with the complete tuple of bits observed
-/

namespace Papers.arxiv_2611_05981.LocalLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw

variable {l n : ℕ} {C : ℝ} {A : Type} [Fintype A]

theorem wt_point (x y : A) [DecidableEq A] :
    (Pinning.point x).wt y = if y = x then 1 else 0 := by
  have h := E_point x (fun z ↦ if z = y then 1 else 0)
  simpa [E, eq_comm] using h

theorem withHead_point (b : Bool) (x : Assignment l) :
    withHead (if b then 1 else 0) (Pinning.point x) = Pinning.point (Fin.cons b x) := by
  refine dist_eq fun z ↦ ?_
  have hb : (if b then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 := by cases b <;> simp
  rw [withHead]
  simp only [wt_point, coin_wt hb]
  simp only [eq_comm (a := z), cons_eq]
  cases b <;> cases z 0 <;> simp [signed, eq_comm]

/-- Average a test of the completely revealed tuple. -/
@[expose] def full (f : Test l) (P : Law l) :=
  E P fun x ↦ f P (Pinning.point x)

theorem full_abs {f : Test l} (hf : Controls C f) (P : Law l) : |full f P| ≤ C :=
  (abs_E _ _).trans (E_le fun _ _ ↦ hf.bound _ _)

theorem full_diff {f : Test l} (hf : Controls C f) (P Q : Law l) :
    |full f P - full f Q| ≤ 3 * C * tv P Q := by
  have h := E_abs_sub P Q (fun x ↦ f Q (Pinning.point x)) (fun _ ↦ hf.bound _ _)
  rw [show 3 * C * tv P Q = C * tv P Q + 2 * C * tv P Q by ring]
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ h)
  unfold full
  rw [← E_sub]
  exact (abs_E _ _).trans (E_le fun _ _ ↦ hf.first _ _ _)

theorem full_cons (f : Test (l + 1)) (p : Fin l → ℝ) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    full f (independentBits (Fin.cons u p)) =
      E (independentBits p) fun x ↦
        u * f (withHead u (independentBits p)) (withHead 1 (Pinning.point x)) +
        (1 - u) * f (withHead u (independentBits p)) (withHead 0 (Pinning.point x)) := by
  have ht (x : Assignment l) : withHead 1 (Pinning.point x) = Pinning.point (Fin.cons true x) :=
    withHead_point true x
  have hh (x : Assignment l) : withHead 0 (Pinning.point x) = Pinning.point (Fin.cons false x) :=
    withHead_point false x
  rw [full, ← withHead_bits, E, sum_cons, Fintype.sum_bool]
  simp only [ht, hh]
  simp only [E, withHead, Fin.cons_zero, Fin.tail_cons, coin_wt hu, signed,
    ↓reduceIte, Bool.false_eq_true, mul_add, sum_add_distrib, mul_assoc, mul_left_comm u,
    mul_left_comm (1 - u)]

theorem copies_reveal (X : Signal) (f : Test l) :
    copies (reveal X) f = E (iid X.law l)
      (fun x ↦ full f (independentBits (X.prior ∘ x))) := by
  induction l with
  | zero =>
    have he (P : Law 0) : P = Pinning.point (Fin.elim0 : Assignment 0) := by
      refine dist_eq fun x ↦ ?_
      have hh := P.total
      rw [Fintype.sum_subsingleton _ x] at hh
      rw [hh, wt_point, ite_eq_left (Subsingleton.elim _ _)]
    simp only [copies, full, he, E_const]
  | succ l ih =>
    rw [← tuple_all (reveal X) (reveal X), tuple_cons, tuple_all, ih, E_iid_cons X.law,
      E_pair, E_comm X.law]
    refine E_congr fun x _ ↦ ?_
    unfold full
    simp only [leading, reveal_test]
    rw [E_comm]
    refine E_congr fun z _ ↦ ?_
    rw [Ordinary.map_cons]
    exact (full_cons f _ (X.closed z)).symm

end

end

end Papers.arxiv_2611_05981.LocalLaw
