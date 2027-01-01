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

public import Papers.arxiv_2611_05981.LocalProject

/-!
# Conditioning on the exterior and summing over its nonempty fibers
-/

namespace Papers.arxiv_2611_05981.LocalLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw

variable {n l a : ℕ} {B C : Type}

/-- Retain exactly the values outside U. The fixed values in U carry no information. -/
@[expose] def see (U : Finset (Fin n)) (x : Assignment n) : Assignment n :=
  fun i ↦ if i ∈ U then false else x i

theorem see_eq (U : Finset (Fin n)) (x y : Assignment n) :
    see U x = see U y ↔ ∀ i ∉ U, x i = y i := by
  constructor
  · intro h i hi
    simpa only [see, ite_eq_right hi] using congrFun h i
  intro h
  funext i
  by_cases hi : i ∈ U
  · simp [see, hi]
  simp [see, hi, h i hi]

open scoped Classical in
/-- The solutions realizing a particular observation. -/
@[expose] def cell (T : Finset (Assignment n)) (e : Assignment n → B) (a : B) :=
  T.filter fun x ↦ e x = a

theorem mem_cell {T : Finset (Assignment n)} {e : Assignment n → B} {a : B}
    {x : Assignment n} : x ∈ cell T e a ↔ x ∈ T ∧ e x = a := by simp [cell]

/-- Expected test of the joint prior and posterior under observation e. The
normalization gives zero when the solution set is empty. -/
@[expose] def trial (T : Finset (Assignment n)) (I : Fin l → Fin n)
    (e : Assignment n → B) (f : Test l) :=
  (∑ x ∈ T, f (restrict T I) (restrict (cell T e (e x)) I)) / T.card

theorem trial_mean {T : Finset (Assignment n)} (h : T.Nonempty) (I : Fin l → Fin n)
    (e : Assignment n → B) (f : Test l) :
    trial T I e f = E (uniformSet T)
      (fun x ↦ f (restrict T I) (restrict (cell T e (e x)) I)) :=
  (uniform_E h _).symm

theorem trial_empty {T : Finset (Assignment n)} (h : ¬T.Nonempty)
    (I : Fin l → Fin n) (e : Assignment n → B) (f : Test l) : trial T I e f = 0 := by
  simp [trial, not_nonempty_iff_eq_empty.mp h]

theorem trial_bound (T : Finset (Assignment n)) (I : Fin l → Fin n)
    (e : Assignment n → B) {f : Test l} {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ p q, |f p q| ≤ b) : |trial T I e f| ≤ b := by
  by_cases h : T.Nonempty
  · rw [trial_mean h]
    exact (abs_E _ _).trans (E_le fun _ _ ↦ hf _ _)
  rw [trial_empty h, abs_zero]
  exact hb

theorem trial_congr (T : Finset (Assignment n)) (I : Fin l → Fin n)
    {e : Assignment n → B} {e' : Assignment n → C}
    (h : ∀ x y, e x = e y ↔ e' x = e' y) (f : Test l) : trial T I e f = trial T I e' f := by
  classical
  have he (x) : cell T e (e x) = cell T e' (e' x) := filter_congr fun y _ ↦ h y x
  simp only [trial, he]

theorem trial_cells [Fintype B] (T : Finset (Assignment n)) (I : Fin l → Fin n)
    (e : Assignment n → B) (f : Test l) :
    trial T I e f =
      (∑ a, ((cell T e a).card : ℝ) * f (restrict T I) (restrict (cell T e a) I)) / T.card := by
  classical
  rw [trial, ← sum_fiberwise T e]
  congr 1
  refine sum_congr rfl fun a _ ↦ ?_
  change ∑ x ∈ cell T e a, _ = _
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun x hx ↦ by rw [(mem_cell.mp hx).2]

end

end

end Papers.arxiv_2611_05981.LocalLaw
