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

public import Papers.arxiv_2611_05981.SoftFieldCommute
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Two independent clouds grouped by their combined number of points
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

open Finset

variable {A B M : Type} [AddCommMonoid M] {p : A → ℝ} {q : B → ℝ} {f : M → ℝ}

/-- Sum of all contributions with combined size n, before normalization. -/
@[expose] def joint (p : A → ℝ) (y : A → M) (q : B → ℝ) (z : B → M)
    (f : M → ℝ) (n : ℕ) (t : M) :=
  ∑ ij ∈ antidiagonal n, coeff p y (coeff q z f ij.2) ij.1 t

theorem joint_zero (p : A → ℝ) (y : A → M) (q : B → ℝ) (z : B → M)
    (f : M → ℝ) (t : M) :
    joint p y q z f 0 t = f t := by
  simp [joint, coeff_zero]

theorem joint_succ (hp : ∀ i, 0 ≤ p i) (hs : Summable p)
    (hq : ∀ i, 0 ≤ q i) (hr : Summable q) (hf : Probe f) (y : A → M) (z : B → M)
    (n : ℕ) (t : M) :
    ((n : ℝ) + 1) * joint p y q z f (n + 1) t =
      applyShifts p y (joint p y q z f n) t + applyShifts q z (joint p y q z f n) t := by
  let g (ij : ℕ × ℕ) := coeff p y (coeff q z f ij.2) ij.1
  have hg (ij : ℕ × ℕ) : Probe (g ij) :=
    (hf.coeff_test hq hr z ij.2).coeff_test hp hs y ij.1
  let a (ij : ℕ × ℕ) := (ij.1 : ℝ) * g ij t
  let b (ij : ℕ × ℕ) := (ij.2 : ℝ) * g ij t
  have he : ((n : ℝ) + 1) * joint p y q z f (n + 1) t =
      (∑ ij ∈ antidiagonal (n + 1), a ij) + ∑ ij ∈ antidiagonal (n + 1), b ij := by
    rw [← sum_add_distrib, joint, mul_sum]
    refine sum_congr rfl fun ij hij ↦ ?_
    have h : (ij.1 : ℝ) + ij.2 = n + 1 := by exact_mod_cast mem_antidiagonal.mp hij
    rw [← h, add_mul]
  rw [he, Nat.sum_antidiagonal_succ (f := a), Nat.sum_antidiagonal_succ' (f := b)]
  change _ = applyShifts p y (fun x ↦ ∑ ij ∈ antidiagonal n, g ij x) t +
    applyShifts q z (fun x ↦ ∑ ij ∈ antidiagonal n, g ij x) t
  rw [shifts_sum hp hs y hg, shifts_sum hq hr z hg]
  simp only [a, b, Nat.cast_zero, zero_mul, zero_add, Nat.cast_succ]
  refine congrArg₂ (· + ·) (sum_congr rfl fun ij _ ↦ ?_) (sum_congr rfl fun ij _ ↦ ?_)
  · exact coeff_succ (hf.coeff_test hq hr z ij.2) hp hs y ij.1 t
  · simp only [g, coeff_comm hp hs hq hr hf y z]
    exact coeff_succ (hf.coeff_test hp hs y ij.1) hq hr z ij.2 t

/-- Rearrange a summable array by total index. -/
theorem hasSum_diagonal {u : ℕ × ℕ → ℝ} {s : ℝ} (h : HasSum u s) :
    HasSum (fun n ↦ ∑ ij ∈ antidiagonal n, u ij) s := by
  have ht : HasSum (fun i : Σ n : ℕ, ↥(antidiagonal n) ↦ u i.2) s :=
    HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.mpr h
  exact ht.sigma fun n ↦ by
    rw [← sum_finset_coe]
    exact hasSum_fintype _

theorem joint_series (hp : ∀ i, 0 ≤ p i) (hs : Summable p)
    (hq : ∀ i, 0 ≤ q i) (hr : Summable q) (hf : Probe f) (y : A → M) (z : B → M) (t : M) :
    HasSum (fun n ↦ joint p y q z f n t)
      (exp (∑' i, q i) * (exp (∑' i, p i) *
        applyShifts (weight p) (shift y) (applyShifts (weight q) (shift z) f) t)) := by
  let u (ij : ℕ × ℕ) := coeff p y (coeff q z f ij.2) ij.1 t
  have h (i : ℕ) : HasSum (fun j ↦ u (i, j)) (exp (∑' j, q j) *
      coeff p y (applyShifts (weight q) (shift z) f) i t) := by
    rw [← shifts_coeff (weight_nonneg hq) (weight_total hq hr).summable hp hs hf]
    simp only [u, coeff_comm hp hs hq hr hf y z]
    exact coeff_series (hf.coeff_test hp hs y i) hq hr z t
  have h' := (coeff_series (hf.shifts (weight_nonneg hq) (weight_total hq hr).summable
    (shift z)) hp hs y t).mul_left (exp (∑' j, q j))
  have hu : Summable u := by
    refine (summable_prod_of_nonneg (f := u) (fun ij ↦
      ((hf.coeff_test hq hr z ij.2).coeff_test hp hs y ij.1).nonneg t)).mpr
        ⟨fun i ↦ (h i).summable, ?_⟩
    simp only [fun i ↦ (h i).tsum_eq]
    exact h'.summable
  apply hasSum_diagonal (u := u)
  apply hu.hasSum_iff.mpr
  rw [hu.tsum_prod]
  simpa only [fun i ↦ (h i).tsum_eq] using h'.tsum_eq

end

end

end Papers.arxiv_2611_05981.SoftField
