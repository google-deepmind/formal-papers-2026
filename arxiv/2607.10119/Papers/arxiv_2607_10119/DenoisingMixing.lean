module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.

Source: Chunyang Wang, Yuichi Yoshida, and Zihan Zhang, arXiv:2607.10119v1.
-/

public import Papers.arxiv_2607_10119.Entropy
import Papers.arxiv_2607_10119.EntropyMixing
import Papers.arxiv_2607_10119.EntropyPushforward
import CslibFrontier.Probability.PMF.Expect

/-!
# Modified log-Sobolev bound for finite down-up chains

At a fixed time, the information state and the terminal state give a joint law.
The associated down-up chain resamples the information state given the terminal
state, and then draws a terminal state from its posterior law.
-/

namespace Papers.arxiv_2607_10119

public section

open scoped BigOperators ENNReal

variable {X A : Type*} [Fintype X] [Fintype A]

/-- The down-up kernel of the joint law of the terminal and information states.
At a terminal state of zero marginal mass, the chain stays at that state. -/
@[expose] noncomputable def posteriorDownUpKernel (ν : PMF (X × A)) (x : X) : PMF X := by
  classical
  exact if hx : 0 < fiberMass ν Prod.fst x then
    ((conditionalPMF ν Prod.fst x hx).map (fun z ↦ z.val.2)).bind (fun a ↦
      if ha : 0 < fiberMass ν Prod.snd a then
        (conditionalPMF ν Prod.snd a ha).map (fun z ↦ z.val.1)
      else PMF.pure x)
  else PMF.pure x

/-- At a terminal state of positive marginal mass, the down-up kernel acts
by taking posterior means and then conditioning on the terminal state. -/
theorem expectation_posteriorDownUpKernel (ν : PMF (X × A)) (f : X → ℝ) (z : X × A)
    (hz : 0 < fiberMass ν Prod.fst z.1) :
    expectation (posteriorDownUpKernel ν z.1) f =
      conditionalExpectation ν Prod.fst
        (conditionalExpectation ν Prod.snd (fun y ↦ f y.1)) z := by
  classical
  rw [posteriorDownUpKernel, dite_eq_left hz]
  unfold expectation
  rw [Cslib.Probability.PMF.sum_bind_mul]
  change expectation ((conditionalPMF ν Prod.fst z.1 hz).map (fun y ↦ y.val.2)) _ = _
  rw [expectation_pmf_map, conditionalExpectation_eq_expectation ν Prod.fst hz]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : 0 < (ν y.val).toReal
  · have ha : 0 < fiberMass ν Prod.snd y.val.2 := fiberMass_pos ν Prod.snd h
    dsimp only
    rw [dite_eq_left ha]
    change _ * expectation ((conditionalPMF ν Prod.snd y.val.2 ha).map (fun x ↦ x.val.1)) f = _
    rw [expectation_pmf_map, conditionalExpectation_eq_expectation ν Prod.snd ha]
  · have hzero : (ν y.val).toReal = 0 := le_antisymm (le_of_not_gt h) ENNReal.toReal_nonneg
    rw [conditionalPMF_toReal, hzero, zero_div, zero_mul, zero_mul]

private theorem expectation_mul_conditionalExpectation_fst (ν : PMF (X × A))
    (f : X → ℝ) (g : X × A → ℝ) :
    expectation ν (fun z ↦ f z.1 * conditionalExpectation ν Prod.fst g z) =
      expectation ν (fun z ↦ f z.1 * g z) := by
  classical
  rw [← expectation_conditionalExpectation ν Prod.fst (fun z ↦ f z.1 * g z)]
  apply Finset.sum_congr rfl
  intro z _
  dsimp only
  by_cases h : 0 < (ν z).toReal
  · have hz : 0 < fiberMass ν Prod.fst z.1 := fiberMass_pos ν Prod.fst h
    rw [conditionalExpectation_eq_expectation ν Prod.fst hz,
      conditionalExpectation_eq_expectation ν Prod.fst hz]
    congr 1
    simp only [expectation, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hcoord : y.val.1 = z.1 := y.property
    rw [hcoord, mul_left_comm]
  · have hzero : (ν z).toReal = 0 := le_antisymm (le_of_not_gt h) ENNReal.toReal_nonneg
    simp only [hzero, zero_mul]

private theorem expectation_mul_posteriorDownUpKernel (ν : PMF (X × A)) (f g : X → ℝ) :
    expectation (ν.map Prod.fst) (fun x ↦ f x * expectation (posteriorDownUpKernel ν x) g) =
      expectation ν (fun z ↦ f z.1 * conditionalExpectation ν Prod.snd (fun y ↦ g y.1) z) := by
  rw [expectation_pmf_map]
  conv_rhs => rw [← expectation_mul_conditionalExpectation_fst]
  apply Finset.sum_congr rfl
  intro z _
  dsimp only
  by_cases h : 0 < (ν z).toReal
  · rw [expectation_posteriorDownUpKernel _ _ _ (fiberMass_pos ν Prod.fst h)]
  · have hzero : (ν z).toReal = 0 := le_antisymm (le_of_not_gt h) ENNReal.toReal_nonneg
    simp only [hzero, zero_mul]

/-- The down-up kernel satisfies detailed balance for the terminal marginal. -/
theorem posteriorDownUpKernel_detailedBalance (ν : PMF (X × A)) (x y : X) :
    ν.map Prod.fst x * posteriorDownUpKernel ν x y =
      ν.map Prod.fst y * posteriorDownUpKernel ν y x := by
  classical
  let f (z : X) : ℝ := if z = x then 1 else 0
  let g (z : X) : ℝ := if z = y then 1 else 0
  have h :
      expectation (ν.map Prod.fst) (fun z ↦ f z * expectation (posteriorDownUpKernel ν z) g) =
      expectation (ν.map Prod.fst) (fun z ↦ g z * expectation (posteriorDownUpKernel ν z) f) := by
    rw [expectation_mul_posteriorDownUpKernel, expectation_mul_posteriorDownUpKernel,
      expectation_mul_conditionalExpectation ν Prod.snd (fun z ↦ f z.1) (fun z ↦ g z.1),
      expectation_mul_conditionalExpectation ν Prod.snd (fun z ↦ g z.1) (fun z ↦ f z.1)]
    congr 1
    funext z
    exact mul_comm _ _
  have h₁ := ENNReal.mul_ne_top ((ν.map Prod.fst).apply_ne_top x)
    ((posteriorDownUpKernel ν x).apply_ne_top y)
  have h₂ := ENNReal.mul_ne_top ((ν.map Prod.fst).apply_ne_top y)
    ((posteriorDownUpKernel ν y).apply_ne_top x)
  apply (ENNReal.toReal_eq_toReal_iff' h₁ h₂).mp
  simpa only [ENNReal.toReal_mul, expectation, f, g, ite_mul, mul_ite, one_mul, zero_mul,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h

/-- The down-up kernel is stationary for the terminal marginal. -/
theorem posteriorDownUpKernel_stationary (ν : PMF (X × A)) :
    (ν.map Prod.fst).bind (posteriorDownUpKernel ν) = ν.map Prod.fst := by
  classical
  ext x
  have h := expectation_mul_posteriorDownUpKernel ν (fun _ ↦ 1)
    (fun y ↦ if y = x then 1 else 0)
  simp only [one_mul, expectation_conditionalExpectation] at h
  rw [← expectation_pmf_map ν Prod.fst (fun y : X ↦ if y = x then 1 else 0)] at h
  change (∑ y, (ν.map Prod.fst y).toReal *
    ∑ w, (posteriorDownUpKernel ν y w).toReal * (if w = x then 1 else 0)) =
      ∑ y, (ν.map Prod.fst y).toReal * (if y = x then 1 else 0) at h
  rw [← Cslib.Probability.PMF.sum_bind_mul] at h
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp h

/-- Expected posterior entropy is bounded by the Dirichlet form of the
stochastic down-up chain. -/
theorem expectedConditionalEntropy_le_posteriorDownUpDirichlet (ν : PMF (X × A))
    (f : X → ℝ) (hf : ∀ x, 0 < f x) :
    expectedConditionalEntropy ν Prod.snd (fun z ↦ f z.1) ≤
      expectation (ν.map Prod.fst) (fun x ↦ f x * (Real.log (f x) -
        expectation (posteriorDownUpKernel ν x) (fun y ↦ Real.log (f y)))) := by
  simp only [mul_sub, expectation_sub]
  rw [expectation_mul_posteriorDownUpKernel, expectation_pmf_map ν Prod.fst]
  simpa only [mul_sub, expectation_sub] using
    expectedConditionalEntropy_le_heatBathDirichlet ν Prod.snd (fun z ↦ f z.1) (fun z ↦ hf z.1)

/-- The cited entropy conservation criterion in §2.4 for a finite information space.
If expected posterior entropy controls the terminal entropy with factor `κ`, then
the modified log-Sobolev constant of the associated down-up chain is at least `κ⁻¹`. -/
theorem posteriorDownUp_modifiedLogSobolev (ν : PMF (X × A)) {κ : ℝ} (hκ : 0 < κ)
    (hConservation : ∀ f : X → ℝ, (∀ x, 0 ≤ f x) →
      entropy (ν.map Prod.fst) f ≤ κ * expectedConditionalEntropy ν Prod.snd (fun z ↦ f z.1))
    (f : X → ℝ) (hf : ∀ x, 0 < f x) :
    κ⁻¹ * entropy (ν.map Prod.fst) f ≤ expectation (ν.map Prod.fst)
      (fun x ↦ f x * (Real.log (f x) -
        expectation (posteriorDownUpKernel ν x) (fun y ↦ Real.log (f y)))) := by
  have h := (hConservation f (fun x ↦ (hf x).le)).trans
    (mul_le_mul_of_nonneg_left
      (expectedConditionalEntropy_le_posteriorDownUpDirichlet ν f hf) hκ.le)
  rw [← div_eq_inv_mul, div_le_iff₀ hκ, mul_comm]
  exact h

end

end Papers.arxiv_2607_10119
