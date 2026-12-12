module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.

Source: Chunyang Wang, Yuichi Yoshida, and Zihan Zhang, arXiv:2607.10119v1.
-/

public import Papers.arxiv_2607_10119.Entropy
public import Papers.arxiv_2607_10119.Simplicial

/-!
# Total entropy under successive reveals

The conditional law of total entropy in the simplicial-vertex argument of Section 4.1.
-/

namespace Papers.arxiv_2607_10119

public section

open scoped BigOperators ENNReal

variable {Ω A B : Type*} [Fintype Ω]

/-- The law of total entropy inside the fibers of a coarser statistic. -/
theorem expectedConditionalEntropy_refinement_add (μ : PMF Ω) (coarse : Ω → A)
    (fine : Ω → B) (hrefine : ∀ ⦃y z : Ω⦄, fine y = fine z → coarse y = coarse z)
    (f : Ω → ℝ) :
    expectedConditionalEntropy μ coarse f =
      expectedConditionalEntropy μ coarse (conditionalExpectation μ fine f) +
        expectedConditionalEntropy μ fine f := by
  classical
  have h (x : Ω) :
      conditionalEntropy μ coarse f x =
        conditionalEntropy μ coarse (conditionalExpectation μ fine f) x +
          conditionalExpectation μ coarse (conditionalEntropy μ fine f) x := by
    by_cases hx : 0 < fiberMass μ coarse (coarse x)
    · rw [conditionalEntropy_eq_entropy μ coarse hx,
        conditionalEntropy_eq_entropy μ coarse hx,
        ← expectedConditionalEntropy_refinement μ coarse hx fine hrefine f]
      have htotal := law_total_entropy (conditionalPMF μ coarse (coarse x) hx)
        (fun y ↦ fine y.val) (fun y ↦ f y.val)
      have hce : conditionalExpectation (conditionalPMF μ coarse (coarse x) hx)
          (fun y ↦ fine y.val) (fun y ↦ f y.val) =
          fun y ↦ conditionalExpectation μ fine f y.val :=
        funext (conditionalExpectation_refinement μ coarse (coarse x) hx fine hrefine f)
      simpa only [hce] using htotal
    · simp [conditionalEntropy, conditionalExpectation, hx]
  unfold expectedConditionalEntropy
  rw [show conditionalEntropy μ coarse f = _ from funext h]
  have hsum : expectation μ (fun x ↦ conditionalEntropy μ coarse
        (conditionalExpectation μ fine f) x +
        conditionalExpectation μ coarse (conditionalEntropy μ fine f) x) =
      expectation μ (conditionalEntropy μ coarse (conditionalExpectation μ fine f)) +
        expectation μ (conditionalExpectation μ coarse (conditionalEntropy μ fine f)) := by
    simp only [expectation, mul_add, Finset.sum_add_distrib]
  rw [hsum, expectation_conditionalExpectation]

variable {V C : Type*} [Fintype V] [Fintype C] {G : SimpleGraph V}

/-- The entropy decomposition of Equation (7), obtained by refining the color
class with the full coloring away from the deleted vertex and its indicator. -/
theorem colorClass_entropy_delete_vertex (μ : PMF (G.Coloring C)) (v : V) (c : C)
    (f : G.Coloring C → ℝ) :
    let fine := fun σ : G.Coloring C ↦ (deleteVertexColoring v σ, σ v = c)
    expectedConditionalEntropy μ (fun σ ↦ σ.colorClass c) f =
      expectedConditionalEntropy μ (fun σ ↦ σ.colorClass c) (conditionalExpectation μ fine f) +
        expectedConditionalEntropy μ fine f := by
  dsimp only
  apply expectedConditionalEntropy_refinement_add
  intro σ τ h
  have hdelete := congrArg Prod.fst h
  have hindicator := congrArg Prod.snd h
  ext w
  by_cases hw : w = v
  · subst w
    exact Iff.of_eq hindicator
  · have hpoint := congrArg (fun σ' ↦ σ' ⟨w, hw⟩) hdelete
    change σ w = c ↔ τ w = c
    simp only [deleteVertexColoring_apply] at hpoint
    rw [hpoint]

end

end Papers.arxiv_2607_10119
