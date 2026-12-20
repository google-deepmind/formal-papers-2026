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

public import Papers.arxiv_2611_05981.LocalProduct

/-!
# Independent ordinary tree experiments at two consecutive depths
-/

namespace Papers.arxiv_2611_05981.LocalLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw

variable {l b a : ℕ} {A B : Type}

/-- Use the first source for the initial b coordinates, the second for the others. -/
@[expose] def selectAt (b : ℕ) (p : A → ℝ) (q : B → ℝ)
    (x : Fin l → A) (y : Fin l → B) (i : Fin l) :=
  if i.val < b then p (x i) else q (y i)

theorem select_cons (b : ℕ) (p : A → ℝ) (q : B → ℝ) (u : A) (v : B)
    (x : Fin l → A) (y : Fin l → B) :
    selectAt (b + 1) p q (Fin.cons u x) (Fin.cons v y) =
      Fin.cons (p u) (selectAt b p q x y) := by
  funext i
  cases i using Fin.cases <;> simp [selectAt]

theorem select_append (hb : b ≤ l) (p : A → ℝ) (q : B → ℝ)
    (x : Fin l → A) (y : Fin l → B) (u : Fin a → A) (v : Fin a → B) :
    selectAt b p q (Fin.append x u) (Fin.append y v) =
      Fin.append (selectAt b p q x y) (q ∘ v) := by
  funext i
  cases i using Fin.addCases
  · simp [selectAt]
  · next i =>
    have he : ¬ l + i.val < b := by omega
    simp [selectAt, he]

/-- Test of a tuple of independent copies of X and Y. Only b copies of X and
l minus b of Y are read, so the other sampled values integrate out. -/
@[expose] def tuple (X Y : Signal) (b : ℕ) (f : Test l) :=
  E (iid X.law l) fun x ↦ E (iid Y.law l) fun y ↦
    f (independentBits (selectAt b X.prior Y.prior x y))
      (independentBits (selectAt b X.post Y.post x y))

/-- Test of a tuple at a single depth. -/
@[expose] def copies (X : Signal) (f : Test l) :=
  E (iid X.law l) fun x ↦
    f (independentBits (X.prior ∘ x)) (independentBits (X.post ∘ x))

theorem tuple_zero (X Y : Signal) (f : Test l) : tuple X Y 0 f = copies Y f := by
  have he (p : X.Sample → ℝ) (q : Y.Sample → ℝ) (x : Fin l → X.Sample) (y : Fin l → Y.Sample) :
      selectAt 0 p q x y = q ∘ y := funext fun _ ↦ ite_eq_right (Nat.not_lt_zero _)
  simp only [tuple, he, E_const, copies]

theorem tuple_all (X Y : Signal) (f : Test l) : tuple X Y l f = copies X f := by
  have he (p : X.Sample → ℝ) (q : Y.Sample → ℝ) (x : Fin l → X.Sample) (y : Fin l → Y.Sample) :
      selectAt l p q x y = p ∘ x := funext fun i ↦ ite_eq_left i.isLt
  simp only [tuple, he, E_const, copies]

theorem tuple_abs (X Y : Signal) (b : ℕ) {f : Test l} {C : ℝ} (h : ∀ p q, |f p q| ≤ C) :
    |tuple X Y b f| ≤ C :=
  (abs_E _ _).trans (E_le fun _ _ ↦ (abs_E _ _).trans (E_le fun _ _ ↦ h _ _))

/-- Average a test after adding an independent head experiment. -/
@[expose] def leading (X : Signal) (f : Test (l + 1)) : Test l :=
  fun p q ↦ X.test fun u v ↦ f (withHead u p) (withHead v q)

theorem tuple_cons (X Y : Signal) (b : ℕ) (f : Test (l + 1)) :
    tuple X Y (b + 1) f = tuple X Y b (leading X f) := by
  rw [tuple, E_iid_cons, E_pair]
  simp only [E_iid_cons Y.law, E_pair, select_cons, E_const]
  rw [E_comm X.law]
  refine E_congr fun x _ ↦ ?_
  rw [E_comm X.law]
  simp only [leading, Signal.test, withHead_bits]

/-- Append a freshly sampled block of independent sites. -/
@[expose] def trailing (Y : Signal) (l a : ℕ) (f : Test (l + a)) : Test l :=
  fun p q ↦ E (iid Y.law a) fun y ↦
    f (followed p (independentBits (Y.prior ∘ y)))
      (followed q (independentBits (Y.post ∘ y)))

theorem tuple_append (X Y : Signal) (hb : b ≤ l) (f : Test (l + a)) :
    tuple X Y b f = tuple X Y b (trailing Y l a f) := by
  rw [tuple, E_iid_append (j := l)]
  simp only [E_iid_append (j := l) Y.law, select_append hb, E_const]
  simp only [tuple, trailing, followed_bits]

end

end

end Papers.arxiv_2611_05981.LocalLaw
