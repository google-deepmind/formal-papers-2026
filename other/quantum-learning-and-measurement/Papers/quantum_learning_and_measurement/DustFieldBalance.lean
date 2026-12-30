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

public import Papers.quantum_learning_and_measurement.DustFieldSky
public import Papers.quantum_learning_and_measurement.DustFieldAgreement

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Internal accelerations have zero mass dipole
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Field

open Set Filter Topology
open scoped ComplexConjugate


variable {ι : Type*} [DecidableEq ι]

theorem opposite (r p : XYZ) (t : ℝ) :
    inverseCube (sqDist (r-p)) t = inverseCube (sqDist (p-r)) t := by
  have hs : sqDist (r-p) t = sqDist (p-r) t := by
    unfold sqDist
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.sub_apply]
    ring
  rw [inverseCube,inverseCube,hs]

omit [DecidableEq ι] in
theorem action (i j : ι) (m : ι → ℝ) (x : ι → XYZ) (k : Fin 3) (t : ℝ) :
    m i * force (m j) (x j-x i) k t = -(m j * force (m i) (x i-x j) k t) := by
  rw [force,force,opposite (x j) (x i)]
  simp only [Pi.sub_apply]
  ring

theorem balance (s : Finset ι) (m : ι → ℝ) (x : ι → XYZ) (k : Fin 3) (t : ℝ) :
    (∑ i ∈ s, m i * planets s m x i k t) = 0 := by
  let f (i j : ι) := m i * force (m j) (x j-x i) k t
  have h : (∑ i ∈ s, ∑ j ∈ s, f i j) = -(∑ i ∈ s, ∑ j ∈ s, f i j) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun j _ => action j i m x k t)
  have ht : (∑ i ∈ s, ∑ j ∈ s, f i j) = 0 := by linarith only [h]
  refine Eq.trans ?_ ht
  apply Finset.sum_congr rfl
  intro i hi
  rw [planets,Finset.mul_sum]
  change (∑ j ∈ s.erase i, f i j) = _
  rw [Finset.sum_erase_eq_sub hi]
  have hz : f i i = 0 := by simp [f,force]
  rw [hz,sub_zero]

theorem projected_balance (s : Finset ι) (m : ι → ℝ) (x : ι → XYZ) (b : Basis) (t : ℝ) :
    dipole s (fun i => (m i:ℂ)) (fun i => project b (planets s m x i) t) = 0 := by
  simp only [dipole,project,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k _
  have he := congrArg Complex.ofReal (balance s m x k t)
  rw [Complex.ofReal_sum,Complex.ofReal_zero] at he
  simp only [Complex.ofReal_mul] at he
  calc
    _ = b k * ∑ i ∈ s, (m i:ℂ)*planets s m x i k t := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = 0 := by rw [he,mul_zero]

end QuantumLearning.Receiver.Grain.Field


end

end Papers.quantum_learning_and_measurement
