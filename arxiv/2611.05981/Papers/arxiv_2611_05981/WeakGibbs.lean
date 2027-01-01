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

public import Papers.arxiv_2611_05981.LocalProduct

/-!
# Gluing weighted child trees and averaging over their boundaries
-/

namespace Papers.arxiv_2611_05981.Weak

public section

noncomputable section

open Real Filter MeasureTheory Pinning
open scoped Topology ENNReal

open Finset Ordinary LocalLaw TreeUpdate

variable {A : Type} [Fintype A] {d N : ℕ}

/-- Law of each child's observed boundary and the corresponding probability
of bit one. The child index runs through all the slots of the new clauses. -/
structure ChildLaw (A : Type) [Fintype A] (l : ℕ) where
  /-- Boundary distribution in a child subtree before attachment. -/
  boundary : Fin l → CoreLaw.Dist A
  /-- Conditional root probabilities in the child subtrees. -/
  conditional : Fin l → A → ℝ
  closed : ∀ i y, conditional i y ∈ Set.Icc (0 : ℝ) 1
  interior : ∀ i, E (boundary i) (conditional i) ∈ Set.Ioo (0 : ℝ) 1

namespace ChildLaw

variable {l : ℕ} (c : ChildLaw A l)

/-- The child prior probabilities before observing any boundaries. -/
@[expose] def prior (i : Fin l) := E (c.boundary i) (c.conditional i)

/-- The child probabilities given all the observed boundaries. -/
@[expose] def report (y : Fin l → A) (i : Fin l) := c.conditional i (y i)

theorem prior_mem (i : Fin l) : c.prior i ∈ Set.Icc (0 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self (c.interior i)

theorem coin_mean (i : Fin l) (b : Bool) :
    E (c.boundary i) (fun y ↦ (coin (c.conditional i y)).wt b) = (coin (c.prior i)).wt b := by
  simp only [coin_wt (c.closed i _), coin_wt (c.prior_mem i)]
  cases b
  · simp only [signed, Bool.false_eq_true, ↓reduceIte, E_sub, E_const, prior]
  · rfl

theorem average_bits (x : Assignment l) :
    E (CoreLaw.draw c.boundary) (fun y ↦ (independentBits (c.report y)).wt x) =
      (independentBits c.prior).wt x := by
  simpa only [c.coin_mean, independentBits, CoreLaw.draw, report] using E_draw_product c.boundary
    (fun i a ↦ (coin (c.conditional i a)).wt (x i))

theorem average_event (B : Assignment l → Prop) :
    E (CoreLaw.draw c.boundary) (fun y ↦ (independentBits (c.report y)).pr B) =
      (independentBits c.prior).pr B := by
  classical
  simp only [CoreLaw.Dist.pr, E_sum, c.average_bits]

variable (t : ChildLaw A (N * d)) (s : Fin N → Signs d)

/-- Integrating the acceptance probability conditional on the child boundaries
recovers the unconditional root weight for either proposed value. -/
theorem average_weight (b : Bool) :
    E (CoreLaw.draw t.boundary)
      (fun y ↦ weight b (rows N d ℝ (t.report y)) s) =
      weight b (rows N d ℝ t.prior) s := by
  have he (y : Fin (N * d) → A) := accept_bits
    (u := t.report y) (fun i ↦ t.closed i (y i)) s b
  simp only [← he, t.average_event, accept_bits t.prior_mem]

theorem average_normalizer :
    E (CoreLaw.draw t.boundary)
      (fun y ↦ normalizer (rows N d ℝ (t.report y)) s) =
      normalizer (rows N d ℝ t.prior) s := by
  simp only [normalizer, E_add, t.average_weight]

end ChildLaw

end

end

end Papers.arxiv_2611_05981.Weak
