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

public import Papers.arxiv_2611_05981.BallLimitProduct

/-!
# Covariance of two bounded observations of marked neighborhoods
-/

namespace Papers.arxiv_2611_05981.BallLimit

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw Augmentation Filter
open scoped Topology

variable {d r : ℕ} {P : Policy d} {α C : ℝ} {i : Index}

/-- A bounded local observable. It reads the same values from a single marked
ball or from the components of a disjoint pair. -/
structure TestAt (d r : ℕ) (C : ℝ) (i : Index) where
  /-- Test of the finite formula at a vertex. -/
  read : Vertex d i → Graph d i → Assignment (size d i.1) → ℝ
  /-- Test of the limiting rooted tree. -/
  test : Tree d → ℝ
  bound : ∀ v, Uniform C (read v)
  limitBound : Bdd C test
  at_root : ∀ v, Compatible [r] [v] [] (read v) (single test)
  at_pair : ∀ v w, v ≠ w → ∀ F x ts, Realizes [r, r] [v, w] [] F x ts →
    read v F x = test (firstTree ts) ∧ read w F x = test (firstTree ts.tail)

theorem finite_sub (P : Policy d) (i : Index) (f g : Graph d i → Assignment (size d i.1) → ℝ) :
    finite P i (fun F x ↦ f F x - g F x) = finite P i f - finite P i g := by
  simp only [finite, formula, E_sub]

theorem finite_scale (P : Policy d) (i : Index)
    (f : Graph d i → Assignment (size d i.1) → ℝ) (c : ℝ) :
    finite P i (fun F x ↦ f F x * c) = finite P i f * c := by
  simp only [finite, formula, E_scale]

theorem finite_const (P : Policy d) (i : Index) (c : ℝ) :
    finite P i (fun _ _ ↦ c) = c := by simp only [finite, formula, E_const]

theorem covariance (e : Estimate P α C [r] 0) (e₂ : Estimate P α (C * C) [r, r] 0)
    (hα : 0 ≤ α) (T : TestAt d r C i) (v w : Vertex d i) :
    let m := tree P (rate d α) r T.test
    let p := fun F x ↦ (T.read v F x - m) * (T.read w F x - m)
    finite P i p ≤ e₂.err i + 2 * C * e.err i + (if v = w then 4 * C ^ 2 else 0) := by
  intro m p
  have hm : |m| ≤ C := tree_contracts P (rate_nonneg d hα) r T.limitBound
  have hc := (abs_nonneg _).trans hm
  by_cases hv : v = w
  · rw [ite_eq_left hv]
    refine le_add_of_nonneg_of_le (add_nonneg (e₂.pos _) (mul_nonneg (by positivity)
      (e.pos _))) ((le_abs_self _).trans (finite_bound _ _ ?_))
    intro F x
    unfold p
    rw [hv, abs_mul]
    have ht := (abs_sub _ _).trans (add_le_add (T.bound w F x) hm)
    exact (mul_self_le_mul_self (abs_nonneg _) ht).trans_eq (by ring)
  rw [ite_eq_right hv, add_zero]
  have h₁ (v : Vertex d i) : |finite P i (T.read v) - m| ≤ e.err i := by
    have hh := e.compare i [v] [] _ (single T.test) rfl ⟨rfl, by simp⟩ (T.bound v)
      (fun _ ↦ T.limitBound _) (T.at_root v)
    rw [single_eq] at hh
    exact hh
  let q := fun F x ↦ T.read v F x * T.read w F x
  have h₂ : |finite P i q - m * m| ≤ e₂.err i := by
    let g := both (fun x y ↦ T.test x * T.test y)
    have hq : Uniform (C * C) q := by
      intro F x
      unfold q
      rw [abs_mul]
      exact mul_le_mul (T.bound v _ _) (T.bound w _ _) (abs_nonneg _) hc
    have hg : Bdd (C * C) g := by
      intro ts
      unfold g both
      rw [abs_mul]
      exact mul_le_mul (T.limitBound _) (T.limitBound _) (abs_nonneg _) hc
    have hh : Compatible [r, r] [v, w] [] q g := by
      intro F x ts he
      obtain ⟨ha, hb⟩ := T.at_pair v w hv F x ts he
      exact congrArg₂ (· * ·) ha hb
    have ht := e₂.compare i [v, w] [] _ _ rfl ⟨rfl, by simp [hv]⟩ hq hg hh
    rw [both_product] at ht
    exact ht
  have hm' (v : Vertex d i) : -(C * e.err i) ≤ (finite P i (T.read v) - m) * m := by
    have he := mul_le_mul (h₁ v) hm (abs_nonneg _) (e.pos _)
    rw [← abs_mul, mul_comm (e.err i)] at he
    exact (abs_le.mp he).1
  have hp : p = fun F x ↦ q F x - T.read v F x * m - (T.read w F x * m - m * m) := by
    funext F x
    unfold p q
    ring
  rw [hp, finite_sub, finite_sub, finite_sub, finite_scale, finite_scale, finite_const]
  linarith only [(abs_le.mp h₂).2, hm' v, hm' w]

end

end

end Papers.arxiv_2611_05981.BallLimit
