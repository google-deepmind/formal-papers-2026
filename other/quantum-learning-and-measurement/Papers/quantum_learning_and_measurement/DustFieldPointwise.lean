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

public import Papers.quantum_learning_and_measurement.DustFieldBalance

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The source terms computed from positions and velocities agree at one epoch
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Field

open Set Filter Topology
open scoped ComplexConjugate


variable {ι : Type*} [LinearOrder ι]

/-- `directionsAt` is given by `project b (x i) t`. -/
def directionsAt (x : ι → XYZ) (b : Basis) (t : ℝ) (i : ι) := project b (x i) t

theorem two_calculations (s : Finset ι) (m : ι → ℝ) (x v : ι → XYZ)
    (b : Basis) (t c D : ℝ) (hm : mass s (fun i => (m i : ℂ)) ≠ 0)
    (hz : dipole s (fun i => (m i : ℂ)) (directionsAt x b t) = 0)
    (hv : dipole s (fun i => (m i : ℂ)) (directionsAt v b t) = 0) :
    sourceAt b s m x v c D field t =
      pairTide s (fun i => (m i:ℂ)) (directionsAt x b t) (directionsAt v b t)
        (directionsAt (planets s m x) b t) (directionsAt (rates s m x v) b t)
        (directionsAt (changes s m x v) b t) / ((c:ℂ)^4*D) := by
  have ha : dipole s (fun i => (m i:ℂ)) (directionsAt (planets s m x) b t) = 0 :=
    projected_balance s m x b t
  rw [agreement _ _ _ _ _ _ _ hm hz hv ha,div_eq_mul_inv,Finset.sum_mul]
  unfold sourceAt collect
  apply Finset.sum_congr rfl
  intro i _
  simp only [field,skyPath,coefficients,directionsAt]
  ring

end QuantumLearning.Receiver.Grain.Field


end

end Papers.quantum_learning_and_measurement
