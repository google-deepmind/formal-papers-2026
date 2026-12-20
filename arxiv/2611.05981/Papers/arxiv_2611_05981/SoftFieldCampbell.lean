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

public import Papers.arxiv_2611_05981.SoftFieldPoisson
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The first-moment formula for a marked ordered Poisson cloud
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

open Finset

variable {A : Type} {p y : A → ℝ} {s : ℝ}

private theorem first_point (hp : ∀ i, 0 ≤ p i) (hs : Summable p)
    (hy : HasSum (fun i ↦ p i * y i) s) (n : ℕ) :
    HasSum (fun x : Fin (n + 1) → A ↦ weight p ⟨n + 1, x⟩ * y (x 0))
      (s * (∑' x, weight p ⟨n, x⟩) / ((n : ℝ) + 1)) := by
  have h := (weight_total hp hs).summable.sigma_factor n
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ A)).hasSum_iff]
  refine ((hy.mul h.hasSum (summable_mul_of_summable_norm hy.summable.norm
    h.norm)).div_const _).congr_fun ?_
  rintro ⟨a, x⟩
  simp only [Function.comp_apply, Fin.consEquiv_apply, Fin.prod_univ_succ, weight,
    Fin.cons_zero, Fin.cons_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp

private theorem marked_layer (hp : ∀ i, 0 ≤ p i) (hs : Summable p)
    (hy : HasSum (fun i ↦ p i * y i) s) (n : ℕ) :
    HasSum (fun x : Fin (n + 1) → A ↦ weight p ⟨n + 1, x⟩ * shift y ⟨n + 1, x⟩)
      (s * ∑' x, weight p ⟨n, x⟩) := by
  let r := s * (∑' x, weight p ⟨n, x⟩) / ((n : ℝ) + 1)
  have h (i : Fin (n + 1)) : HasSum (fun x : Fin (n + 1) → A ↦
      weight p ⟨n + 1, x⟩ * y (x i)) r := by
    let e := Equiv.swap (0 : Fin (n + 1)) i
    rw [← (e.arrowCongr (Equiv.refl A)).hasSum_iff]
    refine (first_point hp hs hy n).congr_fun ?_
    intro x
    have hi : e.symm i = 0 := by simp [e]
    have he : (∏ j, p ((e.arrowCongr (Equiv.refl A)) x j)) = ∏ j, p (x j) :=
      e.symm.prod_comp (fun j ↦ p (x j))
    simp only [Function.comp_apply, weight, he]
    simp only [Equiv.arrowCongr_apply, Function.comp_apply, hi, Equiv.refl_apply]
  have ht := hasSum_sum (s := univ) (fun i _ ↦ h i)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
    r, mul_div_cancel₀ _ (by positivity : (n : ℝ) + 1 ≠ 0)] at ht
  simpa only [shift, mul_sum] using ht

/-- Campbell's formula for a nonnegative mark with finite intensity integral. -/
theorem cloud_mean (hp : ∀ i, 0 ≤ p i) (hs : Summable p)
    (hn : ∀ i, 0 ≤ y i) (hy : HasSum (fun i ↦ p i * y i) s) :
    HasSum (fun x ↦ weight p x * shift y x) s := by
  let g (n : ℕ) := ∑' x, weight p ⟨n, x⟩
  let b (j : ℕ) : ℝ := match j with
    | 0 => 0
    | n + 1 => s * g n
  have hu : HasSum g 1 := (weight_total hp hs).sigma fun n ↦
    ((weight_total hp hs).summable.sigma_factor n).hasSum
  have hb : HasSum b s := by
    rw [← hasSum_nat_add_iff' 1, sum_range_one, show b 0 = 0 from rfl, sub_zero]
    simpa only [mul_one] using hu.mul_left s
  have h (n : ℕ) : HasSum (fun x ↦ weight p ⟨n, x⟩ * shift y ⟨n, x⟩) (b n) := by
    cases n with
    | zero => simp [shift, b]
    | succ n => exact marked_layer hp hs hy n
  have hz (x : Cloud A) : 0 ≤ weight p x * shift y x :=
    mul_nonneg (weight_nonneg hp x) (sum_nonneg fun _ _ ↦ hn _)
  refine hb.sigma_of_hasSum h ((summable_sigma_of_nonneg hz).mpr
    ⟨fun n ↦ (h n).summable, ?_⟩)
  simpa only [fun n ↦ (h n).tsum_eq] using hb.summable

end

end

end Papers.arxiv_2611_05981.SoftField
