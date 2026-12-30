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

public import Papers.quantum_learning_and_measurement.ResetBridgePriorEnergy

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


/-- `energy` is given by `∑ i, grad s q h x i ^ 2`. -/
def energy (s : Split D d) (q : Coordinates d κ) (h : ℝ) (x : κ → ℝ) :=
  ∑ i, grad s q h x i ^ 2

variable [Nonempty D]

theorem energy_integrable (hs : s.DoublesTrace) (hh : 0 < h) (q : Coordinates d κ) :
    IntegrableOn (energy s q h) (box κ h) :=
  integrable_finsetSum _ (fun i _ => grad_integrable hs hh q i)

theorem energy_bound (hs : s.DoublesTrace) (hh : 0 < h) (q : Coordinates d κ) :
    (∫ x in box κ h, energy s q h x) ≤ 10 * Fintype.card κ / h ^ 2 := by
  unfold energy
  rw [integral_finsetSum _ (fun i _ => grad_integrable hs hh q i)]
  have hu (i : κ) : (∫ x in box κ h, grad s q h x i ^ 2) ≤ 10/h^2 :=
    (setIntegral_mono_on (grad_integrable hs hh q i)
      ((major_cont h i).continuousOn.integrableOn_Icc) measurableSet_Icc
      (fun x _ => grad_le hs hh q x i)).trans (major_integral hh i)
  exact (Finset.sum_le_sum (fun i _ => hu i)).trans_eq
    (by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring)

theorem normalized_energy (hs : s.DoublesTrace) (hh : 0 < h) (q : Coordinates d κ) :
    (∫ x in box κ h, 4 * energy s q h x / Z s q h) ≤ 41 * Fintype.card κ / h ^ 2 := by
  rw [integral_div,integral_const_mul, div_le_iff₀ (Z_pos hs q hh)]
  refine (mul_le_mul_of_nonneg_left (energy_bound hs hh q) (by norm_num : (0 : ℝ) ≤ 4)).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (Z_lower hs q hh) (by positivity))
  field_simp
  linarith

end QuantumLearning.Reset.CosinePrior

end

end Papers.quantum_learning_and_measurement
