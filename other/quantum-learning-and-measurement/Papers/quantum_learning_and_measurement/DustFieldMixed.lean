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

public import Papers.quantum_learning_and_measurement.DustFieldSeries

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Cross terms of the barycentric pair expansion
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Field

open Set Filter Topology
open scoped ComplexConjugate


variable {ι : Type*} [LinearOrder ι]

/-- `mixed` is given by `∑ i ∈ s, m i * x i * y i`. -/
def mixed (s : Finset ι) (m x y : ι → ℂ) := ∑ i ∈ s, m i * x i * y i

/-- `both` is given by `∑ i ∈ s, ∑ j ∈ s, if i < j then m i * m j * (x i-x j) * (y i-y j) else 0`.
-/
def both (s : Finset ι) (m x y : ι → ℂ) :=
  ∑ i ∈ s, ∑ j ∈ s,
    if i < j then m i * m j * (x i-x j) * (y i-y j) else 0

omit [LinearOrder ι] in
theorem polar (s : Finset ι) (m x y : ι → ℂ) :
    quad s m (x+y) = quad s m x + quad s m y + 2*mixed s m x y := by
  unfold quad mixed
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.add_apply]
  ring

theorem polar_pair (s : Finset ι) (m x y : ι → ℂ) :
    pairs s m (x+y) = pairs s m x + pairs s m y + 2*both s m x y := by
  unfold pairs both
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i < j <;> simp [h,pair]
  ring

theorem cross_terms (s : Finset ι) (m x y : ι → ℂ)
    (hm : mass s m ≠ 0) (hx : dipole s m x = 0) (hy : dipole s m y = 0) :
    both s m x y = mass s m * mixed s m x y := by
  have h (f : ι → ℂ) (hf : dipole s m f = 0) :
      pairs s m f = quad s m f * mass s m :=
    ((eq_div_iff hm).mp (barycentre s m f hm hf)).symm
  have hz : dipole s m (x+y) = 0 := by
    simp only [dipole,Pi.add_apply,mul_add,Finset.sum_add_distrib] at *
    rw [hx,hy,zero_add]
  have he := h (x+y) hz
  rw [polar_pair,polar,h x hx,h y hy] at he
  linear_combination he/2

end QuantumLearning.Receiver.Grain.Field


end

end Papers.quantum_learning_and_measurement
