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

public import Papers.quantum_learning_and_measurement.DustFieldResidual

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Two attributions of the orbit of the Earth–Moon centre
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Field

open Set Filter Topology
open scoped ComplexConjugate

variable {ι : Type*}

variable [DecidableEq ι]

/-- Retain all the original forces, and multiply the term of the selected
body by the ratio of the original mass to the mass of the remaining system. -/
def orbitalPart (s : Finset ι) (k : ι) (m : ι → ℝ) (x v : ι → XYZ)
    (b : Basis) (t c D : ℝ) :=
  let μ := fun i => (m i:ℂ)
  mass (insert k s) μ / mass s μ *
    field (coefficients m c D k) (skyPath b (insert k s) m x v k) t

/-- Delete the selected body, translate the remaining positions and
velocities to any common origin, and recompute their accelerations,
jerks and snaps. The difference is the Jacobi term plus the change in
the internal tide of the surviving bodies. -/
theorem deleted_source (s : Finset ι) (k : ι) (m : ι → ℝ) (x v : ι → XYZ)
    (b : Basis) (t c D : ℝ) (y u : XYZ)
    (hk : k ∉ s) (hm : mass s (fun i => (m i : ℂ)) ≠ 0)
    (hz : dipole (insert k s) (fun i => (m i : ℂ)) (directionsAt x b t) = 0)
    (hv : dipole (insert k s) (fun i => (m i : ℂ)) (directionsAt v b t) = 0) :
    sourceAt b (insert k s) m x v c D field t -
      sourceAt b s m (fun i => x i-y) (fun i => v i-u) c D field t =
    orbitalPart s k m x v b t c D + recalculation s (insert k s) m x v b t / ((c:ℂ)^4*D) := by
  let S := insert k s
  let d := fun a : ι → XYZ => directionsAt a b t
  let μ := fun i => (m i:ℂ)
  have hr : skyTide S m x v b t =
      internalAlong s S m x v b t + μ k * mass S μ / mass s μ *
        fourth (d x k) (d v k) (d (planets S m x) k)
          (d (rates S m x v) k) (d (changes S m x v) k) :=
    remove_fourth s μ (d x) (d v) (d (planets S m x))
      (d (rates S m x v)) (d (changes S m x v)) k hk hm hz hv
      (projected_balance S m x b t) (jerk_balance S m x v b t) (snap_balance S m x v b t)
  rw [projected_source,projected_source,shift_tide,hr,← changes_only _ _ _ _ _ _ _ hm]
  simp only [orbitalPart,coefficients,field,skyPath,fourth,d,directionsAt,μ,S]
  ring

end QuantumLearning.Receiver.Grain.Field


end

end Papers.quantum_learning_and_measurement
