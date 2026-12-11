module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2607_10119.EntropyAttachment
public import Papers.arxiv_2607_10119.EntropyWSK

import Papers.arxiv_2607_10119.Tensorization

/-!
# Colorwise tensorization under attachment

The retained coloring has its uniform law, and the attachment is tested
inside each fiber of the restriction map.
-/

namespace Papers.arxiv_2607_10119

public section

open scoped BigOperators ENNReal
open Cslib.Probability.PMF (uniformOfFintype)

variable {V W C D : Type*} [Fintype V] [Fintype W] [Fintype C] [DecidableEq C]
variable {G : SimpleGraph V} {H : SimpleGraph W}
variable [Nonempty (G.Coloring C)] [Nonempty (H.Coloring C)]

/-- The colorwise tensorization bounds of a uniform marginal and its fibers
glue when the observation in a fiber depends on the retained coloring only
through its revealed colors. -/
theorem acte_of_uniform_coloring_attachment [Finite D] (base : G.Coloring C → H.Coloring C)
    (hMap : (uniformOfFintype (G.Coloring C)).map base = uniformOfFintype (H.Coloring C))
    (obs : WSKColorPair C → G.Coloring C → D) {K : ℝ}
    (hBase : ACTE (uniformOfFintype (H.Coloring C)) (fun x v ↦ x v) K)
    (hPartition : ∀ i x y,
      (revealOutside i.val (base x), obs i x) = (revealOutside i.val (base y), obs i y) ↔
        revealOutside i.val x = revealOutside i.val y)
    (hind : let μ := uniformOfFintype (G.Coloring C)
      ∀ i x y d, revealOutside i.val (base x) = revealOutside i.val (base y) →
        fiberMass μ (fun z ↦ (base z, obs i z)) (base x, d) / fiberMass μ base (base x) =
          fiberMass μ (fun z ↦ (base z, obs i z)) (base y, d) / fiberMass μ base (base y))
    (hLocal : let μ := uniformOfFintype (G.Coloring C)
      ∀ f : G.Coloring C → ℝ, (∀ y, 0 ≤ f y) →
        ∀ x (h : 0 < fiberMass μ base (base x)),
          letI : DecidablePred (fun y ↦ base y = base x) := Classical.decPred _
          let ν := conditionalPMF μ base (base x) h
          entropy ν (fun y ↦ f y.val) ≤ K * ∑ i,
            expectedConditionalEntropy ν (fun y ↦ obs i y.val) (fun y ↦ f y.val)) :
    ACTE (uniformOfFintype (G.Coloring C)) (fun x v ↦ x v) K := by
  classical
  refine ⟨hBase.1, fun f hf ↦ ?_⟩
  let μ := uniformOfFintype (G.Coloring C)
  let coarse (i : WSKColorPair C) := revealOutside i.val (G := H)
  let g (y : H.Coloring C) := fiberSum μ base y f / fiberMass μ base y
  have hg (y : H.Coloring C) : 0 ≤ g y := by
    apply div_nonneg _ (fiberMass_nonneg μ base y)
    exact Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (hf x)
  have hpull : (fun x ↦ g (base x)) = conditionalExpectation μ base f :=
    funext fun x ↦ (conditionalExpectation_eq_div μ base f x).symm
  have hBound := hBase.2 g hg
  change entropy (uniformOfFintype (H.Coloring C)) g ≤ K * ∑ i ∈ _,
    expectedConditionalEntropy (uniformOfFintype (H.Coloring C)) (revealOutside i) g at hBound
  rw [← sum_wskColorPair, ← hMap, entropy_pmf_map, hpull] at hBound
  have hMarginal : entropy μ (conditionalExpectation μ base f) ≤ K * ∑ i,
      expectedConditionalEntropy μ (coarse i ∘ base) (conditionalExpectation μ base f) := by
    refine hBound.trans_eq (congrArg (K * ·) ?_)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (expectedConditionalEntropy_pmf_map μ base (coarse i) g).trans (congrArg _ hpull)
  have h := entropy_attachment_sum_bound μ uniform_toReal_pos base coarse obs K hBase.1.le f hf
    hind hMarginal (hLocal f hf)
  change entropy μ f ≤ K * ∑ i ∈ _, expectedConditionalEntropy μ (revealOutside i) f
  rw [← sum_wskColorPair]
  refine h.trans_eq (congrArg (K * ·) ?_)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact expectedConditionalEntropy_congr_observe μ _ _ (hPartition i) f

end

end Papers.arxiv_2607_10119
