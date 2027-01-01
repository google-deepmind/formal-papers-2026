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

public import Papers.arxiv_2611_05981.BallLimitCovariance

/-!
# Convergence in probability of the empirical marked ball distribution
-/

namespace Papers.arxiv_2611_05981.BallLimit

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw Augmentation Filter
open scoped Topology

variable {d r : ℕ} {P : Policy d} {α C : ℝ} {i : Index}

theorem interchange {A : Type} [Fintype A] (q : CoreLaw.Dist A)
    (P : Policy d) (i : Index) (f : A → Graph d i → Assignment (size d i.1) → ℝ) :
    finite P i (fun F x ↦ E q (fun a ↦ f a F x)) = E q (fun a ↦ finite P i (f a)) := by
  simp only [finite, formula]
  rw [E_comm q]
  exact E_congr fun _ _ ↦ E_comm _ _ _

theorem finite_mono (P : Policy d) (i : Index)
    {f g : Graph d i → Assignment (size d i.1) → ℝ}
    (h : ∀ F x, f F x ≤ g F x) : finite P i f ≤ finite P i g :=
  E_mono fun _ _ ↦ E_mono fun _ _ ↦ h _ _

/-- The empirical mean of the bounded observable over all sites. -/
@[expose] def average (T : TestAt d r C i) (F : Graph d i) (x : Assignment (size d i.1)) :=
  E (uniformIdx (positive d i.1)) fun v ↦ T.read v F x

theorem average_eq (T : TestAt d r C i) (F : Graph d i) (x : Assignment (size d i.1)) :
    average T F x = (∑ v, T.read v F x) / size d i.1 := by
  simp only [average, E, uniformIdx, ← mul_sum, div_eq_inv_mul]

theorem variance_bound (e : Estimate P α C [r] 0) (e₂ : Estimate P α (C * C) [r, r] 0)
    (hα : 0 ≤ α) (T : TestAt d r C i) :
    finite P i (fun F x ↦ (average T F x - tree P (rate d α) r T.test) ^ 2) ≤
      e₂.err i + 2 * C * e.err i + (size d i.1 : ℝ)⁻¹ * (4 * C ^ 2) := by
  let q := uniformIdx (positive d i.1)
  let m := tree P (rate d α) r T.test
  let a := fun v F x ↦ T.read v F x - m
  have he (F x) : (average T F x - m) ^ 2 =
      E q (fun v ↦ E q fun w ↦ a v F x * a w F x) := by
    simp only [E_mul, E_scale, a, E_sub, E_const, average, q, sq]
  have ht := funext (fun F ↦ funext (he F))
  unfold m at ht
  rw [ht]
  rw [interchange q P i (fun v F x ↦ E q fun w ↦ a v F x * a w F x)]
  refine E_le fun v _ ↦ ?_
  rw [interchange q P i (fun w F x ↦ a v F x * a w F x)]
  refine (E_mono (p := q) (fun w _ ↦ covariance e e₂ hα T v w)).trans_eq ?_
  rw [E_add, E_const]
  simp only [q, E, uniformIdx, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]

/-- Failure probability at tolerance `δ`. -/
@[expose] def failure (P : Policy d) (α δ : ℝ) (T : TestAt d r C i) :=
  finite P i fun F x ↦ if δ ≤ |average T F x - tree P (rate d α) r T.test| then 1 else 0

theorem failure_unit (P : Policy d) (α δ : ℝ) (T : TestAt d r C i) :
    failure P α δ T ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · rw [← finite_const P i 0]
    exact finite_mono _ _ fun _ _ ↦ ite_nonneg zero_le_one le_rfl
  rw [← finite_const P i 1]
  exact finite_mono _ _ fun _ _ ↦ by split <;> norm_num

theorem failure_bound (e : Estimate P α C [r] 0) (e₂ : Estimate P α (C * C) [r, r] 0)
    (hα : 0 ≤ α) (T : TestAt d r C i) {δ : ℝ} (hδ : 0 < δ) :
    failure P α δ T ≤
      (e₂.err i + 2 * C * e.err i + (size d i.1 : ℝ)⁻¹ * (4 * C ^ 2)) / δ ^ 2 := by
  rw [le_div_iff₀ (by positivity), failure, ← finite_scale]
  refine (finite_mono _ _ ?_).trans (variance_bound e e₂ hα T)
  intro F x
  split
  · next he =>
    rw [one_mul]
    exact (pow_le_pow_left₀ hδ.le he 2).trans_eq (sq_abs _)
  rw [zero_mul]
  exact sq_nonneg _

theorem empirical_limit (P : Policy d) (hα : 0 ≤ α) (hC : 0 ≤ C) (r : ℕ)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ i in density α, ∀ T : TestAt d r C i, failure P α δ T < ε := by
  let e := (available P hα hC [r] 0).some
  let e₂ := (available P hα (mul_self_nonneg C) [r, r] 0).some
  have hn : Tendsto (fun i ↦ (size d i.1 : ℝ)⁻¹) (density α) (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp (size_limit d α)).inv_tendsto_atTop
  have hh := ((e₂.small.add (e.small.const_mul (2 * C))).add
    (hn.mul_const (4 * C ^ 2))).div_const (δ ^ 2)
  rw [mul_zero, zero_mul, add_zero, add_zero, zero_div] at hh
  filter_upwards [hh.eventually (gt_mem_nhds hε)] with i hi
  exact fun T ↦ (failure_bound e e₂ hα T hδ).trans_lt hi

end

end

end Papers.arxiv_2611_05981.BallLimit
