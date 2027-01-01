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

public import Papers.quantum_learning_and_measurement.DustFieldMixed

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Equality of the two evaluations of the planetary tide
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Field

open Set Filter Topology
open scoped ComplexConjugate


variable {ι : Type*} [LinearOrder ι]

/-- `pairTide` is given by `(∑ i ∈ s, ∑ k ∈ s, if i < k then m i*m k*12* c4 (z i-z k) (v i-v k) (a
i-a k) (j i-j k) (w i-w k) else 0)/mass s m`. -/
def pairTide (s : Finset ι) (m z v a j w : ι → ℂ) :=
  (∑ i ∈ s, ∑ k ∈ s, if i < k then m i*m k*12*
    c4 (z i-z k) (v i-v k) (a i-a k) (j i-j k) (w i-w k) else 0)/mass s m

theorem expand (s : Finset ι) (m z v a j w : ι → ℂ) :
    pairTide s m z v a j w =
      (both s m z w + 4*both s m v j + 3*both s m a a)/mass s m := by
  unfold pairTide both
  congr 1
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : i < k <;> simp [h,c4]
  ring

theorem agreement (s : Finset ι) (m z v a j w : ι → ℂ)
    (hm : mass s m ≠ 0) (hz : dipole s m z = 0)
    (hv : dipole s m v = 0) (ha : dipole s m a = 0) :
    pairTide s m z v a j w =
      ∑ i ∈ s, m i*(z i*w i + 4*v i*j i + 3*(a i)^2) := by
  have weak (x y : ι → ℂ) (h : dipole s m x = 0) :
      both s m x y = mass s m * mixed s m x y := by
    let c := dipole s m y / mass s m
    have hc : dipole s m (fun i => y i-c) = 0 := by
      rw [split_dipole,show c*mass s m = dipole s m y from div_mul_cancel₀ _ hm,sub_self]
    have ht := cross_terms s m x _ hm h hc
    have hb : both s m x (fun i => y i-c) = both s m x y := by
      simp only [both,sub_sub_sub_cancel_right]
    have hd : mixed s m x (fun i => y i-c) = mixed s m x y - dipole s m x * c := by
      simp only [mixed,dipole,mul_sub,Finset.sum_sub_distrib,Finset.sum_mul]
    rwa [hb,hd,h,zero_mul,sub_zero] at ht
  rw [expand,weak _ _ hz,weak _ _ hv,weak _ _ ha]
  have hs : (∑ i ∈ s, m i*(z i*w i + 4*v i*j i + 3*(a i)^2)) =
      mixed s m z w + 4*mixed s m v j + 3*mixed s m a a := by
    unfold mixed
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hs]
  field_simp

end QuantumLearning.Receiver.Grain.Field


end

end Papers.quantum_learning_and_measurement
