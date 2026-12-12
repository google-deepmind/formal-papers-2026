module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2607_10119.Entropy
import Papers.arxiv_2607_10119.EntropyGluing
import Papers.arxiv_2607_10119.EntropyIndependent
import Papers.arxiv_2607_10119.EntropyRefinement

import CslibFrontier.Probability.PMF.Map
import Mathlib.Tactic.FieldSimp

/-!
# Conditioning on the retained color classes

The first entropy term in the chordal and outerplanar induction steps.
-/

namespace Papers.arxiv_2607_10119

public section

open scoped BigOperators ENNReal

variable {Ω A B D : Type*} [Fintype Ω]

private theorem fiberMass_of_absent (μ : PMF Ω) (stat : Ω → A) (a : A)
    (h : ∀ x, stat x ≠ a) : fiberMass μ stat a = 0 := by
  classical
  simp only [fiberMass, Finset.sum_filter, h, ite_false, Finset.sum_const_zero]

private theorem conditional_pair_map_factorized (μ : PMF Ω)
    (hμ : ∀ x, 0 < (μ x).toReal) (base : Ω → B) (coarse : B → A) (obs : Ω → D)
    (h : ∀ x y d, coarse (base x) = coarse (base y) →
      fiberMass μ (fun z ↦ (base z, obs z)) (base x, d) / fiberMass μ base (base x) =
        fiberMass μ (fun z ↦ (base z, obs z)) (base y, d) / fiberMass μ base (base y))
    (x : Ω) (hx : 0 < fiberMass μ (coarse ∘ base) (coarse (base x)))
    (hb : 0 < fiberMass μ base (base x)) :
    let ν := conditionalPMF μ (coarse ∘ base) (coarse (base x)) hx
    let localLaw := (conditionalPMF μ base (base x) hb).map (fun y ↦ obs y.val)
    ν.map (fun y ↦ (base y.val, obs y.val)) =
      (ν.map (fun y ↦ base y.val)).bind (fun b ↦ localLaw.map (fun d ↦ (b, d))) := by
  classical
  dsimp only
  let c := coarse ∘ base
  let a := coarse (base x)
  let ν := conditionalPMF μ c a hx
  let localLaw := (conditionalPMF μ base (base x) hb).map (fun y ↦ obs y.val)
  let lhs := ν.map (fun y ↦ (base y.val, obs y.val))
  let rhs := (ν.map (fun y ↦ base y.val)).bind (fun b ↦ localLaw.map (fun d ↦ (b, d)))
  change lhs = rhs
  apply PMF.ext
  rintro ⟨b, d⟩
  suffices heq : (lhs (b, d)).toReal = (rhs (b, d)).toReal by
    simpa only [ENNReal.ofReal_toReal (lhs.apply_ne_top _),
      ENNReal.ofReal_toReal (rhs.apply_ne_top _)] using congrArg ENNReal.ofReal heq
  simp only [lhs, rhs, Cslib.Probability.PMF.bind_map_prodMk_apply, ENNReal.toReal_mul,
    pmf_map_toReal_eq_fiberMass]
  by_cases he : ∃ y : {y // c y = a}, base y.val = b
  · obtain ⟨y, rfl⟩ := he
    have hy : coarse (base y.val) = a := y.property
    have hyBase := fiberMass_pos μ base (hμ y.val)
    have hq :
        (localLaw d).toReal =
          fiberMass μ (fun z ↦ (base z, obs z)) (base y.val, d) /
            fiberMass μ base (base y.val) := by
      rw [show (localLaw d).toReal = _ from pmf_map_toReal_eq_fiberMass _ _ _,
        fiberMass_conditionalPMF_eq]
      exact h x y.val d hy.symm
    have hfst :
        fiberMass ν (fun z ↦ base z.val) (base y.val) =
          fiberMass μ base (base y.val) / fiberMass μ c a := by
      dsimp only [ν]
      rw [fiberMass_conditionalPMF_eq μ c a hx base]
      simpa only [c, Function.comp_apply, hy, ite_true] using
        congrArg (· / fiberMass μ c a) (fiberMass_pair_comp μ base coarse a (base y.val))
    have hpair :
        fiberMass ν (fun z ↦ (base z.val, obs z.val)) (base y.val, d) =
          fiberMass μ (fun z ↦ (base z, obs z)) (base y.val, d) / fiberMass μ c a := by
      dsimp only [ν]
      rw [fiberMass_conditionalPMF_eq μ c a hx (fun z ↦ (base z, obs z))]
      simpa only [c, Function.comp_apply, hy, ite_true] using congrArg (· / fiberMass μ c a)
        (fiberMass_pair_comp μ (fun z ↦ (base z, obs z)) (fun u ↦ coarse u.1) a (base y.val, d))
    rw [hfst, hpair, hq]
    field_simp
  · push Not at he
    rw [fiberMass_of_absent ν (fun y ↦ base y.val) b he,
      fiberMass_of_absent ν (fun y ↦ (base y.val, obs y.val)) (b, d)
        (fun y hp ↦ he y (congrArg Prod.fst hp)), zero_mul]

/-- Refining the base observation jointly with a local observation retains at
least the entropy of the coarse base observation when the conditional law of
the local observation depends on the base only through the coarse statistic. -/
theorem expectedConditionalEntropy_gluing_le [Finite B] [Finite D] (μ : PMF Ω)
    (hμ : ∀ x, 0 < (μ x).toReal) (base : Ω → B) (coarse : B → A) (obs : Ω → D)
    (h : ∀ x y d, coarse (base x) = coarse (base y) →
      fiberMass μ (fun z ↦ (base z, obs z)) (base x, d) / fiberMass μ base (base x) =
        fiberMass μ (fun z ↦ (base z, obs z)) (base y, d) / fiberMass μ base (base y))
    (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x) :
    expectedConditionalEntropy μ (coarse ∘ base) (conditionalExpectation μ base f) ≤
      expectedConditionalEntropy μ (fun x ↦ (coarse (base x), obs x))
        (conditionalExpectation μ (fun x ↦ (base x, obs x)) f) := by
  classical
  let c := coarse ∘ base
  let joint (x : Ω) := (base x, obs x)
  let obsPair (x : Ω) := (c x, obs x)
  have hpoint (x : Ω) :
      conditionalEntropy μ c (conditionalExpectation μ base f) x ≤
        conditionalExpectation μ c (conditionalEntropy μ obsPair
          (conditionalExpectation μ joint f)) x := by
    have hx := fiberMass_pos μ c (hμ x)
    have hb := fiberMass_pos μ base (hμ x)
    let ν := conditionalPMF μ c (c x) hx
    let q := (conditionalPMF μ base (base x) hb).map (fun y ↦ obs y.val)
    let base' (y : {y // c y = c x}) := base y.val
    let obs' (y : {y // c y = c x}) := obs y.val
    let f' (y : {y // c y = c x}) := f y.val
    have hν (y : {y // c y = c x}) : 0 < (ν y).toReal := by
      rw [conditionalPMF_toReal]
      exact div_pos (hμ y.val) hx
    have hind := conditional_pair_map_factorized μ hμ base coarse obs h x hx hb
    have hbound := entropy_base_le_conditionalEntropy_independent ν hν base' obs' q hind f'
      (fun y ↦ hf y.val)
    have hbase : conditionalExpectation ν base' f' =
        fun y ↦ conditionalExpectation μ base f y.val :=
      funext (conditionalExpectation_refinement μ c (c x) hx base
        (fun {_ _} h ↦ congrArg coarse h) f)
    have hjoint : conditionalExpectation ν (fun y ↦ (base' y, obs' y)) f' =
        fun y ↦ conditionalExpectation μ joint f y.val :=
      funext (conditionalExpectation_refinement μ c (c x) hx joint
        (fun {_ _} h ↦ congrArg (fun z : B × D ↦ coarse z.1) h) f)
    have hobs (y z : {y // c y = c x}) : obs' y = obs' z ↔ obsPair y.val = obsPair z.val := by
      change obs y.val = obs z.val ↔ (c y.val, obs y.val) = (c z.val, obs z.val)
      simp only [Prod.mk.injEq, y.property, z.property, true_and]
    rw [conditionalEntropy_eq_entropy μ c hx,
      ← expectedConditionalEntropy_refinement μ c hx obsPair
        (fun {_ _} h ↦ congrArg Prod.fst h) (conditionalExpectation μ joint f)]
    simpa only [hbase, hjoint, expectedConditionalEntropy_congr_observe ν obs' _ hobs] using hbound
  change expectation μ (conditionalEntropy μ c (conditionalExpectation μ base f)) ≤
    expectation μ (conditionalEntropy μ obsPair (conditionalExpectation μ joint f))
  rw [← expectation_conditionalExpectation μ c (conditionalEntropy μ obsPair
    (conditionalExpectation μ joint f))]
  exact Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hpoint x) ENNReal.toReal_nonneg

variable {J : Type*} [Fintype J]

/-- Combine entropy bounds on the retained law and the attachment fibers.
The local observations are conditionally independent of the fine retained
statistic given its coarse reveal. This is the common induction step in
the two outerplanar attachment cases. -/
theorem entropy_attachment_sum_bound [Finite B] [Finite D] (μ : PMF Ω)
    (hμ : ∀ x, 0 < (μ x).toReal) (base : Ω → B) (coarse : J → B → A)
    (obs : J → Ω → D) (K : ℝ) (hK : 0 ≤ K) (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hind : ∀ i x y d, coarse i (base x) = coarse i (base y) →
      fiberMass μ (fun z ↦ (base z, obs i z)) (base x, d) / fiberMass μ base (base x) =
        fiberMass μ (fun z ↦ (base z, obs i z)) (base y, d) / fiberMass μ base (base y))
    (hBase : entropy μ (conditionalExpectation μ base f) ≤
      K * ∑ i, expectedConditionalEntropy μ (coarse i ∘ base) (conditionalExpectation μ base f))
    (hLocal : ∀ x (h : 0 < fiberMass μ base (base x)),
      letI : DecidablePred (fun y ↦ base y = base x) := Classical.decPred _
      let ν := conditionalPMF μ base (base x) h
      entropy ν (fun y ↦ f y.val) ≤ K * ∑ i,
        expectedConditionalEntropy ν (fun y ↦ obs i y.val) (fun y ↦ f y.val)) :
    entropy μ f ≤ K * ∑ i, expectedConditionalEntropy μ
      (fun x ↦ (coarse i (base x), obs i x)) f := by
  classical
  let fine (i : J) (x : Ω) := (base x, obs i x)
  let reveal (i : J) (x : Ω) := (coarse i (base x), obs i x)
  have hfirst : entropy μ (conditionalExpectation μ base f) ≤ K * ∑ i,
      expectedConditionalEntropy μ (reveal i) (conditionalExpectation μ (fine i) f) := by
    apply hBase.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) hK)
    intro i _
    exact expectedConditionalEntropy_gluing_le μ hμ base (coarse i) (obs i) (hind i) f hf
  have hsecond : expectedConditionalEntropy μ base f ≤
      K * ∑ i, expectedConditionalEntropy μ (fine i) f := by
    have hpoint (x : Ω) : conditionalEntropy μ base f x ≤ K * ∑ i,
        conditionalExpectation μ base (conditionalEntropy μ (fine i) f) x := by
      have hpos := fiberMass_pos μ base (hμ x)
      let ν := conditionalPMF μ base (base x) hpos
      have heq (i : J) :
          expectedConditionalEntropy ν (fun y ↦ obs i y.val) (fun y ↦ f y.val) =
            conditionalExpectation μ base (conditionalEntropy μ (fine i) f) x := by
        have hObs (y z : {y // base y = base x}) :
            obs i y.val = obs i z.val ↔ fine i y.val = fine i z.val := by
          change obs i y.val = obs i z.val ↔
            (base y.val, obs i y.val) = (base z.val, obs i z.val)
          simp only [Prod.mk.injEq, y.property, z.property, true_and]
        exact (expectedConditionalEntropy_congr_observe ν (fun y ↦ obs i y.val)
          (fun y ↦ fine i y.val) hObs (fun y ↦ f y.val)).trans
          (expectedConditionalEntropy_refinement μ base hpos (fine i)
            (fun {_ _} h ↦ congrArg Prod.fst h) f)
      rw [conditionalEntropy_eq_entropy μ base hpos]
      refine (hLocal x hpos).trans_eq (congrArg (K * ·) ?_)
      exact Finset.sum_congr rfl fun i _ ↦ heq i
    unfold expectedConditionalEntropy
    calc
      _ ≤ expectation μ (fun x ↦ ∑ i, K *
          conditionalExpectation μ base (conditionalEntropy μ (fine i) f) x) := by
        apply Finset.sum_le_sum
        intro x _
        apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
        exact (hpoint x).trans_eq (Finset.mul_sum _ _ _)
      _ = _ := by
        rw [expectation_weighted_sum, Finset.mul_sum]
        simp only [expectation_conditionalExpectation]
  rw [law_total_entropy μ base f]
  apply (add_le_add hfirst hsecond).trans_eq
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (expectedConditionalEntropy_refinement_add μ (reveal i) (fine i)
    (fun {_ _} h ↦ congrArg (fun p : B × D ↦ (coarse i p.1, p.2)) h) f).symm

end

end Papers.arxiv_2607_10119
