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

public import Papers.quantum_learning_and_measurement.CombFactorUniformPoly

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The quantum-process cost theorem with trace-norm error

One sequence of finite sech schedules with common isometries works
for all testers. The converse allows general legal serial protocols.
The exact worst cost is a semidefinite maximum. Finite quadratic trial
optimizations converge to the dual objective uniformly over testers.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset Band
open scoped Matrix Topology ComplexConjugate InnerProductSpace ComplexOrder
variable {P : List Port} {G R : Register} {κ : ℝ}

open scoped Matrix.Norms.Elementwise
variable {J : Response P}

/-- Limiting worst charges under uniform Choi trace error on the
real frequency axis and convergence at the reference. -/
def traceCosts (κ : ℝ) (J : Response P) : Set ℝ :=
  {a | ∃ (d : ℕ → Protocol P) (E : ℕ → ℝ),
    ChoiConvergence κ (fun n => ((d n).response κ).top) J.top ∧
    (∀ n, IsLUB (d n).fees (E n)) ∧ Tendsto E atTop (𝓝 a)}

/-- `traceCharges` is given by `{a | ∃ d : ℕ → Protocol P, ChoiConvergence κ (fun n => ((d
n).response κ).top) J.top ∧ Tendsto (fun n => t.spend (d n).process) atTop (𝓝 a)}`. -/
def traceCharges (κ : ℝ) (J : Response P) (t : Tester P G) : Set ℝ :=
  {a | ∃ d : ℕ → Protocol P,
    ChoiConvergence κ (fun n => ((d n).response κ).top) J.top ∧
    Tendsto (fun n => t.spend (d n).process) atTop (𝓝 a)}

theorem traceCosts_eq (hk : 0 < κ) : traceCosts κ J = protocolCosts κ J := by
  simp only [traceCosts, protocolCosts, choiConvergence_iff hk]
  rfl

theorem traceCharges_eq (hk : 0 < κ) (t : Tester P G) :
    traceCharges κ J t = protocolCharges κ J t := by
  simp only [traceCharges, protocolCharges, choiConvergence_iff hk]
  rfl

theorem filter_finite (hk : 0 < κ) (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0)
    (h : J.Causal) (hj : ContinuousOn J.top boundary)
    (hs : ∀ z ∈ boundary, (J.top z).PosSemidef) :
    BddAbove (allDualValues κ J) ↔ (traceCosts κ J).Nonempty := by
  rw [traceCosts_eq hk]
  exact protocol_minimum_finite hk ha ho h hj hs

/-- For the finite case this combines the implementation, the converse,
the maximum over tester normalizations and polynomial trial exhaustion. -/
theorem filter_minimum (hk : 0 < κ) (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0)
    (h : J.Causal) (hj : ContinuousOn J.top boundary)
    (hs : ∀ z ∈ boundary, (J.top z).PosSemidef)
    (hb : BddAbove (allDualValues κ J)) :
    ∃ (d : ℕ → Apparatus P) (a : ℝ) (L : Sq P ℂ →ₗ[ℝ] ℝ),
      ChoiConvergence κ (fun n => ((d n).response κ).top) J.top ∧
      TesterConvergence κ (fun n => ((d n).response κ).top) J.top ∧
      (∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ {G} (t : Tester P G),
        |t.charge κ (d n) - dualCost κ t.F J.top| < ε) ∧
      Tendsto (fun n => peak κ (d n)) atTop (𝓝 a) ∧
      IsLeast (traceCosts κ J) a ∧ IsLUB (allDualValues κ J) a ∧
      IsLUB (individualCosts κ J) a ∧ IsLUB (finiteMaxima κ J) a ∧
      Set.EqOn L (fun F => dualCost κ F J.top) (testers P) ∧
      IsGreatest (L '' {F | Feasible P F}) a ∧
      (∃ t : Tester P (history P), dualCost κ t.F J.top = a) ∧
      TendstoUniformlyOn (fun n F => polynomialCost κ F J.top n)
        (fun F => dualCost κ F J.top) atTop (testers P) ∧
      ∀ {G} (t : Tester P G), IsLUB (dualValues κ t.F J.top) (dualCost κ t.F J.top) ∧
        IsLeast (traceCharges κ J t) (dualCost κ t.F J.top) := by
  obtain ⟨d,a,hd,hl,hi,hmin,ht⟩ := protocol_minimum hk ha ho h hj hs hb
  obtain ⟨L,hL⟩ := linear_objective hk ha ho h hj hs hb
  obtain ⟨hmax,hw⟩ := attained_maximum ha ho hL hi
  have hc := (choiConvergence_iff hk).mpr hd.uniform
  refine ⟨d,a,L,hc,(testerConvergence_iff hk ha).mpr hc,hd.charges,hd.cost,?_,hl,hi,
    (finiteMaxima_lub hk hj hs).mpr hl,hL,hmax,hw,uniform_polynomial_limit hk ha ho hj hs hb hL,?_⟩
  · rw [traceCosts_eq hk]
    exact hmin
  · intro G t
    rw [traceCharges_eq hk]
    exact ht t

end QuantumLearning.CombFactor

end

end Papers.quantum_learning_and_measurement
