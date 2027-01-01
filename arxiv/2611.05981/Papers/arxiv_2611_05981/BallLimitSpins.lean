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

public import Papers.arxiv_2611_05981.BallLimitExplore

/-!
# Exposing spins and signed rows in the finite formula
-/

namespace Papers.arxiv_2611_05981.BallLimit

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw Augmentation Filter
open scoped Topology

variable {n d : ℕ} {C : ℝ}

theorem insert_average (v : Fin (n + 1)) (f : Assignment (n + 1) → ℝ) :
    E (iid fair (n + 1)) f = E fair fun b ↦ E (iid fair n) fun x ↦ f (insertBit v b x) := by
  rw [E, ← Equiv.sum_comp (Fin.insertNthEquiv (fun _ ↦ Bool) v), Fintype.sum_prod_type]
  simp only [E, insertBit, iid, CoreLaw.draw, fair_wt, prod_const, card_univ,
    Fintype.card_fin, pow_succ', mul_sum, mul_assoc]

theorem resample (v : Fin n) (f : Assignment n → ℝ) :
    E (iid fair n) f = E fair fun b ↦ E (iid fair n) fun x ↦ f (Function.update x v b) := by
  cases n with
  | zero => exact Fin.elim0 v
  | succ n =>
    have he (a b : Bool) (x : Assignment n) :
        Function.update (insertBit v a x) v b = insertBit v b x := by
      funext i
      by_cases hi : i = v
      · rw [hi, Function.update_self, insert_root]
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hi
      rw [Function.update_of_ne hi, ← hj]
      exact (congrFun (drop_insert v a x) j).trans (congrFun (drop_insert v b x) j).symm
    simp only [insert_average v, he, E_const]

/-- A formula together with independent uniform spins. -/
@[expose] def finite (P : Policy d) (i : Index) (f : Graph d i → Assignment (size d i.1) → ℝ) :=
  formula P (fits d i.1) i.2 fun F ↦ E (iid fair (size d i.1)) (f F)

/-- Common bound over formulas and assignments. -/
@[expose] def Uniform (C : ℝ) (f : Instance n (d + 1) → Assignment n → ℝ) :=
  ∀ F, Bdd C (f F)

theorem finite_bound (P : Policy d) (i : Index)
    {f : Graph d i → Assignment (size d i.1) → ℝ} (hf : Uniform C f) :
    |finite P i f| ≤ C :=
  finite_contracts _ fun _ ↦ finite_contracts _ (hf _)

theorem finite_leaf (P : Policy d) (i : Index) (v : Vertex d i)
    (f : Graph d i → Assignment (size d i.1) → ℝ) :
    finite P i f = E fair fun b ↦ finite P i (fun F x ↦ f F (Function.update x v b)) := by
  unfold finite formula
  rw [E_comm fair]
  exact E_congr fun _ _ ↦ resample v _

/-- Conditional experiment at a fixed root degree. -/
@[expose] def conditional (P : Policy d) (i : Index) (v : Vertex d (more 1 i))
    (f : Graph d (more 1 i) → Assignment (size d (more 1 i).1) → ℝ) (N : ℕ) :=
  E fair fun b ↦ E (iid (spoke P (Nat.le_of_succ_le (fits d i.1))) N) fun z ↦
    finite P (fewer 0 N i) (fun F x ↦ f (attach v z F) (insertBit v b x))

theorem conditional_bound (P : Policy d) (i : Index) (v : Vertex d (more 1 i))
    {f : Graph d (more 1 i) → Assignment (size d (more 1 i).1) → ℝ} (hf : Uniform C f) (N : ℕ) :
    |conditional P i v f N| ≤ C :=
  finite_contracts _ fun _ ↦ finite_contracts _ fun _ ↦
    finite_bound _ _ (fun _ _ ↦ hf _ _)

theorem finite_degree (P : Policy d) (i : Index) (v : Vertex d (more 1 i))
    (f : Graph d (more 1 i) → Assignment (size d (more 1 i).1) → ℝ) :
    finite P (more 1 i) f = combine d i (conditional P i v f) := by
  change formula P ((fits d i.1).trans (Nat.le_succ _)) i.2
    (fun F ↦ E (iid fair (size d i.1 + 1)) (f F)) = _
  refine (split_formula P v (fits d i.1) i.2
    (fun F ↦ E (iid fair (size d i.1 + 1)) (f F))).trans ?_
  refine sum_congr rfl fun N _ ↦ ?_
  refine congrArg (degree d i N * ·) ?_
  rw [conditional, E_comm fair]
  refine E_congr fun z _ ↦ ?_
  unfold finite formula
  rw [E_comm fair]
  exact E_congr fun _ _ ↦ insert_average v _

end

end

end Papers.arxiv_2611_05981.BallLimit
