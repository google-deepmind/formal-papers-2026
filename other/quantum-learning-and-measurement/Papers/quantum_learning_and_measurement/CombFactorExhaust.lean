/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.CombFactorDomination
public import Papers.quantum_learning_and_measurement.CombFactorPolynomial

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Polynomial trials exhaust the rational dual

For each tester the finite quadratic maxima increase to its exact cost,
or diverge to positive infinity in the unbounded case. Taking all testers
and degrees also recovers the worst cost.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset Band
open scoped Matrix Topology ComplexConjugate InnerProductSpace ComplexOrder
variable {P : List Port} {G R : Register} {κ : ℝ}

open Metric MeasureTheory Polynomial Real
open scoped Matrix.Norms.Elementwise

variable {I : Type} [Fintype I]

variable {F : Matrix I I ℂ} {J : ℂ → Matrix I I ℂ} {Z : ℝ → Matrix I I ℂ}

theorem polynomial_scores_limit (hk : 0 < κ) (F : Matrix I I ℂ)
    (hj : ContinuousOn J boundary) (hz : Admissible Z) :
    ∃ C : (n : ℕ) → Coeff I n,
      Tendsto (fun n => score κ F J (polynomialTrials κ I n (C n))) atTop
        (𝓝 (score κ F J Z)) := by
  obtain ⟨M,hm,rfl⟩ := hz.factor hk
  obtain ⟨C,hC⟩ := hm.analytic.expansion
  exact ⟨C, disk_approximation_scores hk F hj hm.analytic
    (fun n => analyticPoly_rational (C n)) hC⟩

variable [DecidableEq I]

omit [DecidableEq I] in
theorem polynomial_eventually (hk : 0 < κ) (hf : F.PosSemidef) (hj : ContinuousOn J boundary)
    (hs : ∀ z ∈ boundary, (J z).PosSemidef) {a : ℝ}
    (h : a ∉ upperBounds (dualValues κ F J)) :
    ∀ᶠ n in atTop, a < polynomialCost κ F J n := by
  classical
  have hx : ∃ x ∈ dualValues κ F J, a < x := by
    by_contra! h'
    exact h (fun _ h₀ => h' _ h₀)
  obtain ⟨_,⟨Z,hz,rfl⟩,hx'⟩ := hx
  obtain ⟨C,hC⟩ := polynomial_scores_limit hk F hj hz
  filter_upwards [hC.eventually_const_lt hx'] with n hn
  exact hn.trans_le ((polynomial_maximum hk hf hj hs n).2 ⟨C n,rfl⟩)

omit [DecidableEq I] in
theorem polynomial_limit (hk : 0 < κ) (hf : F.PosSemidef) (hj : ContinuousOn J boundary)
    (hs : ∀ z ∈ boundary, (J z).PosSemidef) (hb : BddAbove (dualValues κ F J)) :
    Tendsto (polynomialCost κ F J) atTop (𝓝 (dualCost κ F J)) := by
  classical
  have hl := dualCost_lub hk hb
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact polynomial_eventually hk hf hj hs (fun h => ha.not_ge (hl.2 h))
  · intro a ha
    exact Eventually.of_forall fun n =>
      (hl.1 (polynomialScores_subset hk F J n (polynomial_maximum hk hf hj hs n).1)).trans_lt ha

omit [DecidableEq I] in
theorem polynomial_infinite (hk : 0 < κ) (hf : F.PosSemidef) (hj : ContinuousOn J boundary)
    (hs : ∀ z ∈ boundary, (J z).PosSemidef) (hb : ¬ BddAbove (dualValues κ F J)) :
    Tendsto (polynomialCost κ F J) atTop atTop := by
  classical
  exact tendsto_atTop.2 fun a =>
    (polynomial_eventually hk hf hj hs (a := a) (fun h => hb ⟨a,h⟩)).mono (fun _ h => h.le)

/-- `finiteMaxima` is given by `{a | ∃ (G : Register) (t : Tester P G) (n : ℕ), polynomialCost κ
t.F J.top n = a}`. -/
def finiteMaxima (κ : ℝ) (J : Response P) : Set ℝ :=
  {a | ∃ (G : Register) (t : Tester P G) (n : ℕ), polynomialCost κ t.F J.top n = a}

theorem finiteMaxima_bounds {J : Response P} (hk : 0 < κ) (hj : ContinuousOn J.top boundary)
    (hs : ∀ z ∈ boundary, (J.top z).PosSemidef) :
    upperBounds (finiteMaxima κ J) = upperBounds (allDualValues κ J) := by
  ext a
  constructor
  · intro ha
    rintro b ⟨_,⟨G,t,rfl⟩,hb⟩
    by_contra! h
    obtain ⟨n,hn⟩ := (polynomial_eventually hk t.positive hj hs
      (a := a) (fun hu => h.not_ge (hu hb))).exists
    exact hn.not_ge (ha ⟨G,t,n,rfl⟩)
  · intro ha
    rintro _ ⟨G,t,n,rfl⟩
    exact ha ⟨t.F,t.mem,polynomialScores_subset hk _ _ n (polynomial_maximum hk t.positive hj hs
        n).1⟩

theorem finiteMaxima_lub {J : Response P} (hk : 0 < κ) (hj : ContinuousOn J.top boundary)
    (hs : ∀ z ∈ boundary, (J.top z).PosSemidef) {a : ℝ} :
    IsLUB (finiteMaxima κ J) a ↔ IsLUB (allDualValues κ J) a := by
  rw [IsLUB, IsLUB, finiteMaxima_bounds hk hj hs]

end QuantumLearning.CombFactor

end

end Papers.quantum_learning_and_measurement
