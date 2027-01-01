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

public import Papers.quantum_learning_and_measurement.ResetBridgePriorGradient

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

open Real

/-- `major` is given by `2 * partialWave h x i ^ 2 + (2/h^2) * root h x ^ 2`. -/
def major (h : ℝ) (x : κ → ℝ) (i : κ) :=
  2 * partialWave h x i ^ 2 + (2/h^2) * root h x ^ 2

theorem major_cont (h : ℝ) (i : κ) : Continuous (fun x => major h x i) :=
  (continuous_const.mul ((partial_cont h i).pow 2)).add
    (continuous_const.mul ((root_cont h).pow 2))

theorem major_integral (hh : 0 < h) (i : κ) :
    (∫ x in box κ h, major h x i) ≤ 10 / h ^ 2 := by
  have hp : IntegrableOn (fun x => 2 * partialWave h x i ^ 2) (box κ h) :=
    (continuous_const.mul ((partial_cont h i).pow 2)).continuousOn.integrableOn_Icc
  have hr : IntegrableOn (fun x : κ → ℝ => (2/h^2) * root h x ^ 2) (box κ h) :=
    (continuous_const.mul ((root_cont h).pow 2)).continuousOn.integrableOn_Icc
  unfold major
  rw [integral_add hp hr,integral_const_mul,integral_const_mul,partial_sq hh,root_sq hh]
  field_simp
  nlinarith [pi_lt_four,pi_pos]

theorem product_energy (hh : 0 < h) :
    (∫ x in box κ h, 4 * ∑ i, partialWave h x i ^ 2) =
      Fintype.card κ * π^2 / h^2 := by
  have hi (i : κ) : IntegrableOn (fun x => partialWave h x i ^ 2) (box κ h) :=
    ((partial_cont h i).pow 2).continuousOn.integrableOn_Icc
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hi i)]
  simp only [partial_sq hh,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

variable [Nonempty D]

theorem grad_le (hs : s.DoublesTrace) (hh : 0 < h) (q : Coordinates d κ) (x : κ → ℝ) (i : κ) :
    grad s q h x i ^ 2 ≤ major h x i := by
  have hc := (sq_le_one_iff₀ (cut_nonneg s q h x)).mpr (cut_le s q h x)
  have hd := dc_bound hs hh q x i
  rw [Real.norm_eq_abs] at hd
  have hd' := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs,inv_pow] at hd'
  have hy := sq_nonneg (partialWave h x i * cut s q h x - root h x * dc s q h x i)
  unfold major grad
  rw [div_eq_mul_inv]
  nlinarith only [hy, mul_le_mul_of_nonneg_left hc (sq_nonneg (partialWave h x i)),
    mul_le_mul_of_nonneg_left hd' (sq_nonneg (root h x))]

theorem grad_integrable (hs : s.DoublesTrace) (hh : 0 < h) (q : Coordinates d κ) (i : κ) :
    IntegrableOn (fun x => grad s q h x i ^ 2) (box κ h) := by
  have hi : IntegrableOn (fun x => major h x i) (box κ h) :=
    (major_cont h i).continuousOn.integrableOn_Icc
  apply Integrable.mono' hi ((grad_meas _ _ _ _).pow_const 2).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact grad_le hs hh q x i

end QuantumLearning.Reset.CosinePrior

end

end Papers.quantum_learning_and_measurement
