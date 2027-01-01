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

public import Papers.quantum_learning_and_measurement.CombFactorCompact
public import Papers.quantum_learning_and_measurement.CombFactorExhaust

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Attained worst-tester optimum

For finite cost the objective is the restriction of a linear functional
on tester normalizations. Compactness gives an actual maximizing pure
tester of history dimension and a semidefinite formulation of the optimum.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset Band
open scoped Matrix Topology ComplexConjugate InnerProductSpace ComplexOrder
variable {P : List Port} {G R : Register} {κ : ℝ}

open scoped Matrix.Norms.Elementwise
variable {J : Response P}

theorem individual_bounded (hb : BddAbove (allDualValues κ J)) :
    ∀ F ∈ testers P, BddAbove (dualValues κ F J.top) := by
  obtain ⟨a,ha⟩ := hb
  exact fun F hF => ⟨a,fun _ hv => ha ⟨F,hF,hv⟩⟩

theorem linear_objective (hk : 0 < κ) (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0)
    (h : J.Causal) (hj : ContinuousOn J.top boundary)
    (hs : ∀ z ∈ boundary, (J.top z).PosSemidef) (hb : BddAbove (allDualValues κ J)) :
    ∃ L : Sq P ℂ →ₗ[ℝ] ℝ, Set.EqOn L (fun F => dualCost κ F J.top) (testers P) := by
  obtain ⟨_,hr⟩ := continuous_realization matrixFejerRiesz hk ha ho h hj hs (individual_bounded hb)
  obtain ⟨L,hL,_⟩ := hr.linear
  exact ⟨L,hL⟩

theorem attained_maximum (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0)
    {L : Sq P ℂ →ₗ[ℝ] ℝ} (hL : Set.EqOn L (fun F => dualCost κ F J.top) (testers P))
    {a : ℝ} (hl : IsLUB (individualCosts κ J) a) :
    IsGreatest (L '' {F | Feasible P F}) a ∧
      ∃ t : Tester P (history P), dualCost κ t.F J.top = a := by
  obtain ⟨t,_⟩ := exists_bell_tester P ha
  obtain ⟨F,hF,hmax⟩ := (testers_compact ha ho).exists_isMaxOn ⟨_,t.mem⟩
    L.continuous_of_finiteDimensional.continuousOn
  have hg : IsGreatest (individualCosts κ J) (L F) := by
    refine ⟨⟨F,hF,(hL hF).symm⟩,?_⟩
    rintro _ ⟨M,hM,rfl⟩
    exact (hL hM).symm.trans_le (hmax hM)
  have he := hg.isLUB.unique hl
  have hf := (tester_iff_feasible ha).mp hF
  constructor
  · refine ⟨⟨F,hf,he⟩,?_⟩
    rintro _ ⟨M,hM,rfl⟩
    exact (hmax ((tester_iff_feasible ha).mpr hM)).trans he.le
  · obtain ⟨t',ht⟩ := feasible_tester ha hf
    exact ⟨t',by rw [ht]; exact (hL hF).symm.trans he⟩

end QuantumLearning.CombFactor

end

end Papers.quantum_learning_and_measurement
