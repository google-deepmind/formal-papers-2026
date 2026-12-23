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

public import Papers.arxiv_2611_05981.WeakGibbs

/-!
# The ordinary posterior and normalizer ratio by Bayes' rule
-/

namespace Papers.arxiv_2611_05981.Weak

public section

noncomputable section

open Real Filter MeasureTheory Pinning
open scoped Topology ENNReal

open Finset Ordinary LocalLaw TreeUpdate

namespace ChildLaw

variable {A : Type} [Fintype A] {d N : ℕ}
  (t : ChildLaw A (N * d)) (s : Fin N → Signs d)

/-- Joint probability of a root bit and boundary values after enforcing the
new clauses. Child bits are conditionally independent before acceptance. -/
@[expose] def joint (b : Bool) (y : Fin (N * d) → A) :=
  (CoreLaw.draw t.boundary).wt y * (independentBits (t.report y)).pr (accepts s b) /
    normalizer (rows N d ℝ t.prior) s

theorem prior_positive (hd : 0 < d) :
    0 < normalizer (rows N d ℝ t.prior) s :=
  add_pos (weight_pos hd _ _ _ fun _ _ ↦ t.interior _)
    (weight_pos hd _ _ _ fun _ _ ↦ t.interior _)

theorem joint_eq (b : Bool) (y : Fin (N * d) → A) :
    t.joint s b y = (CoreLaw.draw t.boundary).wt y *
      weight b (rows N d ℝ (t.report y)) s / normalizer (rows N d ℝ t.prior) s := by
  rw [joint, accept_bits (u := t.report y) (fun i ↦ t.closed i (y i))]

theorem root_marginal (hd : 0 < d) (b : Bool) :
    ∑ y, t.joint s b y = (coin (posterior (rows N d ℝ t.prior) s)).wt b := by
  simp only [joint_eq, ← sum_div]
  change E (CoreLaw.draw t.boundary)
    (fun y ↦ weight b (rows N d ℝ (t.report y)) s) / _ = _
  rw [t.average_weight, div_eq_iff (t.prior_positive s hd).ne', mul_comm _ (normalizer _ _)]
  exact (posterior_weight (r := rows N d ℝ t.prior)
    (fun _ _ ↦ t.prior_mem _) s (t.prior_positive s hd).ne' b).symm

theorem total (hd : 0 < d) :
    ∑ b, ∑ y, t.joint s b y = 1 := by
  simp only [t.root_marginal s hd, CoreLaw.Dist.total]

theorem boundary_marginal (y : Fin (N * d) → A) :
    ∑ b, t.joint s b y = (CoreLaw.draw t.boundary).wt y *
      (normalizer (rows N d ℝ (t.report y)) s / normalizer (rows N d ℝ t.prior) s) := by
  simp only [Fintype.sum_bool, joint_eq, normalizer]
  ring

/-- This factorization includes null boundary events. The reweighted
boundary probability vanishes on them, regardless of the posterior. -/
theorem conditional_root (b : Bool) (y : Fin (N * d) → A) :
    t.joint s b y = (∑ a, t.joint s a y) *
      (coin (posterior (rows N d ℝ (t.report y)) s)).wt b := by
  rw [joint_eq, boundary_marginal]
  let q := rows N d ℝ (t.report y)
  have hq : ∀ j i, q j i ∈ Set.Icc (0 : ℝ) 1 := fun _ _ ↦ t.closed _ _
  have hw : normalizer q s * (coin (posterior q s)).wt b = weight b q s := by
    by_cases h : normalizer q s = 0
    · rw [h, zero_mul]
      have hf := (weight_mem false q s hq).1
      have ht := (weight_mem true q s hq).1
      unfold normalizer at h
      cases b <;> linarith
    exact posterior_weight hq s h b
  unfold q at hw
  rw [← hw]
  ring

end ChildLaw

end

end

end Papers.arxiv_2611_05981.Weak
