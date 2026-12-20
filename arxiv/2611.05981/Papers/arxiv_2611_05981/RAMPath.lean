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

public import Papers.arxiv_2611_05981.RAMRepair
public import Papers.arxiv_2611_05981.RepairDistance
public import Papers.arxiv_2611_05981.RouteCost
import Mathlib.Tactic.Ring

/-!
# Quadratic time for deterministic local routing
-/

namespace Papers.arxiv_2611_05981.RepairRAM

public section

section

open Finset LocalRepair

variable {n m k b : ℕ} {F : Formula n m} {I : Finset (Fin m)} {x : Assignment n}

/-- Compute the disagreement mask, repair, then route only on success.
Use a fixed word allowance per scanned element and output write. -/
@[expose] def path (k b : ℕ) (F : Formula n m) (x y : Assignment n) :
    Option (List (Fin n)) × ℕ :=
  let p := solve k b F univ x (delta x y)
  let c := p.2 + 64 * (n + 1)
  match p.1 with
  | none => (none, c)
  | some a =>
    let r := RouteCost.find F univ x y a.2
    (r.1, c + 64 * r.2)

theorem path_eq (hw : ∀ j, (F j).vars.card ≤ k) (b : ℕ) (x y : Assignment n) :
    (path k b F x y).1 = localPath b F x y := by
  simp only [path, solve_eq hw, localPath, RouteCost.find_eq]
  cases repair b F univ x (delta x y) <;> rfl

/-- Running time multiplier before imposing a density bound. -/
@[expose] def pathFactor (k b : ℕ) := 4 * repairFactor k b + 128 + 64 * (13 + 2 * k)

theorem path_le (hn : 0 < n) (hw : ∀ j, (F j).vars.card ≤ k) (x y : Assignment n) :
    (path k (cutoff k) F x y).2 ≤ pathFactor k (cutoff k) * n * (n + m) := by
  have hs := (quadratic_repair (I := univ) (x := x) (W := delta x y) hn hw).2
  have ha : 64 * (n + 1) ≤ 128 * n * (n + m) :=
    (show 64 * (n + 1) ≤ 128 * n by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
  rw [pathFactor, add_mul, add_mul, add_mul, add_mul]
  unfold path
  dsimp only
  split
  · omega
  next a _ =>
    have hr := (RouteCost.find_bound (F := F) (I := univ) (t := a.2) (y := x) (y' := y)
      (fun j _ ↦ hw j)).2
    rw [card_univ, Fintype.card_fin] at hr
    exact Nat.add_le_add (Nat.add_le_add hs ha)
      ((Nat.mul_le_mul_left 64 hr).trans_eq (by ring))

/-- Uniform on all inputs in the density range, regardless of satisfiability. -/
@[expose] def Quadratic (k b C n : ℕ) :=
  ∀ m, m ≤ 2 ^ k * n → ∀ F : Formula n m, (∀ j, (F j).vars.card ≤ k) →
    ∀ x y, (path k b F x y).1 = localPath b F x y ∧ (path k b F x y).2 ≤ C * n ^ 2

theorem quadratic (k : ℕ) (hn : 0 < n) :
    Quadratic k (cutoff k) (pathFactor k (cutoff k) * (1 + 2 ^ k)) n := by
  intro m hm F hw x y
  refine ⟨path_eq hw _ _ _, (path_le hn hw _ _).trans ?_⟩
  calc
    _ ≤ pathFactor k (cutoff k) * n * (n + 2 ^ k * n) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left hm _)
    _ = _ := by ring

end

end

end Papers.arxiv_2611_05981.RepairRAM
