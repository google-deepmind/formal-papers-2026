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

public import Papers.arxiv_2611_05981.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-!
# Reversibility of adaptive revealing and uniform resampling
-/

namespace Papers.arxiv_2611_05981.Reveal

public section

noncomputable section

open Finset

variable {n m : ℕ} {F : Formula n m} {I : Finset (Fin m)}
  {x y : Assignment n} {R : Finset (Fin n)}

/-- A rule can inspect only coordinates already revealed. The argument
records one bit for each such coordinate. -/
abbrev Rule (n : ℕ) := (R : Finset (Fin n)) → (↥R → Bool) → Finset (Fin n)

/-- Process the rules in order, revealing all requested variables. -/
@[expose] def run (x : Assignment n) : List (Rule n) → Finset (Fin n) → Finset (Fin n)
  | [], R => R
  | f :: fs, R => run x fs (R ∪ f R (fun i ↦ x i))

theorem subset_run (x : Assignment n) (fs : List (Rule n)) (R : Finset (Fin n)) :
    R ⊆ run x fs R := by
  induction fs generalizing R with
  | nil => exact Subset.rfl
  | cons f fs ih => exact subset_union_left.trans (ih _)

/-- Any assignment agreeing with the final transcript follows exactly
the same reveal decisions. -/
theorem run_eq (fs : List (Rule n)) (h : ∀ i ∈ run x fs R, x i = y i) :
    run x fs R = run y fs R := by
  induction fs generalizing R with
  | nil => rfl
  | cons f fs ih =>
    have he : (fun i : ↥R ↦ x i) = (fun i : ↥R ↦ y i) :=
      funext fun i ↦ h i (subset_run x (f :: fs) R i.property)
    rw [run, run, ← he]
    exact ih h

/-- The uniform resampling class of a solution after a fixed list of rules. -/
@[expose] def cell (F : Formula n m) (I : Finset (Fin m)) (R : Finset (Fin n))
    (fs : List (Rule n)) (x : Assignment n) : Finset (Assignment n) :=
  (solutions F I).filter fun y ↦ ∀ i ∈ run x fs R, x i = y i

variable {fs : List (Rule n)}

theorem mem_cell :
    y ∈ cell F I R fs x ↔ Satisfies F I y ∧ ∀ i ∈ run x fs R, x i = y i := by
  simp only [cell, mem_filter, mem_solutions]

theorem self_mem (hx : Satisfies F I x) (R : Finset (Fin n)) (fs : List (Rule n)) :
    x ∈ cell F I R fs x := mem_cell.mpr ⟨hx, fun _ _ ↦ rfl⟩

theorem cell_eq (h : y ∈ cell F I R fs x) :
    cell F I R fs x = cell F I R fs y := by
  have ho := (mem_cell.mp h).2
  ext z
  rw [mem_cell, mem_cell, ← run_eq fs ho]
  exact and_congr_right fun _ ↦ forall_congr' fun i ↦ forall_congr' fun hi ↦ by rw [ho i hi]

/-- The kernel is zero on nonsolutions. At a solution, conditioning is
always defined since the input itself belongs to the resampling class. -/
@[expose] def heat (F : Formula n m) (I : Finset (Fin m)) (R : Finset (Fin n))
    (fs : List (Rule n)) (x y : Assignment n) : ℝ :=
  if Satisfies F I x ∧ y ∈ cell F I R fs x then ((cell F I R fs x).card : ℝ)⁻¹ else 0

theorem heat_nonneg : 0 ≤ heat F I R fs x y := by
  unfold heat
  split <;> positivity

theorem heat_symm : heat F I R fs x y = heat F I R fs y x := by
  have aux (a b : Assignment n) (h : Satisfies F I a ∧ b ∈ cell F I R fs a) :
      Satisfies F I b ∧ a ∈ cell F I R fs b :=
    ⟨(mem_cell.mp h.2).1, cell_eq h.2 ▸ self_mem h.1 R fs⟩
  unfold heat
  split
  next h => rw [ite_eq_left (aux x y h), cell_eq h.2]
  next h => rw [ite_eq_right (mt (aux y x) h)]

theorem sum_heat :
    ∑ y, heat F I R fs x y = if Satisfies F I x then 1 else 0 := by
  by_cases hx : Satisfies F I x
  · have hc : 0 < ((cell F I R fs x).card : ℝ) :=
      Nat.cast_pos.mpr (card_pos.mpr ⟨x, self_mem hx R fs⟩)
    simp only [heat, hx, true_and, ↓reduceIte, ← sum_filter, filter_mem_eq_inter, univ_inter,
      sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']
  · simp [heat, hx]

end

end

end Papers.arxiv_2611_05981.Reveal
