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

public import Papers.arxiv_2611_05981.SoftFieldCompensator
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Commuting independent sums of shifts
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

open Finset

variable {A B M : Type} [AddCommMonoid M] {p : A → ℝ} {q : B → ℝ} {f : M → ℝ}

theorem shifts_scale (p : A → ℝ) (y : A → M) (f : M → ℝ) (a : ℝ) (t : M) :
    applyShifts p y (fun x ↦ a * f x) t = a * applyShifts p y f t := by
  simp only [applyShifts, ← tsum_mul_left, mul_left_comm]

theorem shifts_sum (hp : ∀ i, 0 ≤ p i) (hs : Summable p) (y : A → M)
    {g : B → M → ℝ} (hg : ∀ j, Probe (g j)) (s : Finset B) (t : M) :
    applyShifts p y (fun x ↦ ∑ j ∈ s, g j x) t = ∑ j ∈ s, applyShifts p y (g j) t := by
  simp only [applyShifts, mul_sum]
  exact Summable.tsum_finsetSum fun j _ ↦ (hg j).weighted_sum hp hs _

theorem shifts_comm (hp : ∀ i, 0 ≤ p i) (hs : Summable p)
    (hq : ∀ i, 0 ≤ q i) (hr : Summable q) (hf : Probe f) (y : A → M) (z : B → M) (t : M) :
    applyShifts p y (applyShifts q z f) t = applyShifts q z (applyShifts p y f) t := by
  let F (i : A) (j : B) := p i * (q j * f (t + y i + z j))
  have h : Summable (Function.uncurry F) := by
    have h' := hf.weighted_sum (p := fun w : A × B ↦ p w.1 * q w.2)
      (fun w ↦ mul_nonneg (hp _) (hq _)) (summable_mul_of_summable_norm hs.norm hr.norm)
      (fun w ↦ t + y w.1 + z w.2)
    change Summable fun i : A × B ↦ p i.1 * (q i.2 * f (t + y i.1 + z i.2))
    simpa only [mul_assoc] using h'
  simp only [applyShifts, ← tsum_mul_left]
  refine h.tsum_comm.symm.trans ?_
  exact tsum_congr fun j ↦ tsum_congr fun i ↦ by
    change p i * (q j * f (t + y i + z j)) = _
    rw [add_right_comm t, mul_left_comm]

theorem coeff_comm (hp : ∀ i, 0 ≤ p i) (hs : Summable p)
    (hq : ∀ i, 0 ≤ q i) (hr : Summable q) (hf : Probe f) (y : A → M) (z : B → M)
    (m n : ℕ) : coeff p y (coeff q z f n) m = coeff q z (coeff p y f m) n :=
  funext fun _ ↦ shifts_comm (tupleWeight_nonneg hp m) (tupleWeight_sum hp hs m)
    (tupleWeight_nonneg hq n) (tupleWeight_sum hq hr n) hf _ _ _

theorem shifts_coeff (hp : ∀ i, 0 ≤ p i) (hs : Summable p)
    (hq : ∀ i, 0 ≤ q i) (hr : Summable q) (hf : Probe f) (y : A → M) (z : B → M)
    (n : ℕ) (t : M) :
    applyShifts p y (coeff q z f n) t = coeff q z (applyShifts p y f) n t :=
  shifts_comm hp hs (tupleWeight_nonneg hq n) (tupleWeight_sum hq hr n) hf _ _ _

end

end

end Papers.arxiv_2611_05981.SoftField
