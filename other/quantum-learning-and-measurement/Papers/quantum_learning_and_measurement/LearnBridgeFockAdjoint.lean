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

public import Papers.quantum_learning_and_measurement.LearnBridgeFockReverse

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Backward propagation is the adjoint, without finite-dimensionality
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real TensorProduct
noncomputable section
namespace QuantumLearning.Stationary
namespace Boson
open QuantumLearning.Control (Joint)
open QuantumLearning.Control.Joint
open QuantumLearning.Control.Probe (Op)
open UniformSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {n m k q l : ℕ} {x y f g : E}
open QuantumLearning.Control.Volterra
open QuantumLearning.Control.Series (bound)
variable {a b c t r : ℝ}
variable {F : ℝ → Op H}

theorem tracks (h : Generator F a) (hs : Skew F) (hr : 0 ≤ r)
    {V : ℝ → Op H} (hv : ContinuousOn V (Set.Icc 0 r))
    (he : ∀ t ∈ Set.Icc 0 r, (∫ s in Set.Ico 0 t, F s * V s) = V t - V 0) :
    star (evolve F 0 r) * V r = V 0 := by
  let Z t := V t - evolve F 0 t * V 0
  have hz : ContinuousOn Z (Set.Icc 0 r) :=
    hv.sub ((h.evolution r).mul continuousOn_const)
  have hi (t : ℝ) (ht : t ∈ Set.Icc 0 r) :
      (∫ s in Set.Ico 0 t, F s * Z s) = Z t := by
    unfold Z
    simp only [mul_sub,← mul_assoc]
    rw [integral_sub ((h.timesOn hv).mono_set (Set.Ico_subset_Ico_right ht.2))
      ((h.drive t).mul_const _),integral_mul_const_of_integrable (h.drive t),he _ ht,
      h.integral_eq ht.1,sub_mul,one_mul]
    abel
  have hh := h.variation hs hr (h.timesOn hz) hz hi
  simp only [sub_self,mul_zero,integral_zero] at hh
  unfold Z at hh
  rwa [mul_sub,← mul_assoc,h.left_inverse hs hr,one_mul,sub_eq_zero] at hh

theorem backwards_adjoint (h : Generator F a) (hs : Skew F) (hr : 0 ≤ r) :
    star (evolve F 0 r) = evolve (reverse F r) 0 r := by
  have he := tracks h hs hr (reverse_continuous h r)
    (fun t ht => by rw [backwards h ht.1 ht.2,sub_zero])
  have h₀ : evolve (reverse F r) 0 0 = 1 := by
    have hh := (reverse_generator h r).integral_eq (le_refl 0)
    simp only [Set.Ico_self,setIntegral_empty] at hh
    exact sub_eq_zero.mp hh.symm
  rwa [sub_self,h₀,mul_one,sub_zero] at he

theorem unitary (h : Generator F a) (hs : Skew F) (hr : 0 ≤ r) :
    evolve F 0 r * star (evolve F 0 r) = 1 := by
  have he := (reverse_generator h r).left_inverse (reverse_skew hs r) hr
  rwa [← backwards_adjoint h hs hr,star_star] at he


end Boson
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
