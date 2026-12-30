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

public import Papers.quantum_learning_and_measurement.ResetBridgePriorRisk

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
    ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
variable {κ Ω d D : Type} [Fintype κ] [DecidableEq κ] [Fintype Ω]
  [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  {h B ε δ : ℝ}
open QuantumLearning.Block QuantumLearning.Block.Lower
variable {s : Split D d} {q : Coordinates d κ}
variable {W I : Type} [MeasurableSpace W] [Fintype I]
  {p : Mat d → Measure W} {L M : ℝ} {t : W → κ → ℝ}

variable [Nonempty D]

theorem Measured.vanTrees [Nonempty κ] (hp : Measured q p L) (hL : 0 ≤ L)
    (hs : s.DoublesTrace) (hh : 0 < h) (hr : 2 * radius (Fintype.card D) h ≤ 1 / 2)
    (ht : Measurable t) (hb : ∀ y, t y ∈ box κ M) :
    (Fintype.card κ : ℝ)^2 / (41 * Fintype.card κ / h^2 + L) ≤ measuredBayes s q h p t := by
  have hu := weighted_on_box s q h (hp.continuous hs hh hr ht hb)
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨Ω,_,a,v,ha,hv⟩ := hp.approx ht hb h he
  refine (van_trees hs hh hr ha hL v).trans ?_
  have hi := weighted_on_box s q h (risk_cont ha v).continuousOn
  have hd : IntegrableOn (fun x => density s q h x * ε) (box κ h) :=
    ((density_cont s q h).mul continuous_const).continuousOn.integrableOn_Icc
  have hy : ∫ x in box κ h, density s q h x * ε = ε := by
    rw [integral_mul_const,density_one hs q hh,one_mul]
  unfold bayes measuredBayes
  conv_rhs => rhs; rw [← hy]
  rw [← integral_add hu hd]
  refine setIntegral_mono_on hi (hu.add hd) measurableSet_Icc ?_
  intro x hx
  rw [← mul_add]
  by_cases hz : amp s q h x = 0
  · simp [density,hz]
  have hpos : 0 ≤ density s q h x := div_nonneg (sq_nonneg _) (Z_pos hs q hh).le
  apply mul_le_mul_of_nonneg_left _ hpos
  linarith only [(abs_le.mp (hv x hx (support hs hh hr hz)).2).1]

end QuantumLearning.Reset.CosinePrior

end

end Papers.quantum_learning_and_measurement
