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

public import Papers.quantum_learning_and_measurement.DustFieldOrigin

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The change of the surviving system with its positions and velocities held fixed
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Field

open Set Filter Topology
open scoped ComplexConjugate

variable {ι : Type*}

/-- The five projected coordinates are centred on the surviving system.
The final three are evaluated with the original or the recalculated forces. -/
def tidalChange (s : Finset ι) (m z v a j w A J W : ι → ℂ) :=
  let r := aboutCentre s m
  ∑ i ∈ s, m i *
    (r z i * (r w i - r W i) + 4 * r v i * (r j i - r J i) +
      3 * (r a i - r A i) * (r a i + r A i))

theorem tidal_change (s : Finset ι) (m z v a j w A J W : ι → ℂ) :
    innerTide s m z v a j w - innerTide s m z v A J W =
      tidalChange s m z v a j w A J W := by
  unfold innerTide totalTide fourth tidalChange
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable [DecidableEq ι]

/-- `internalAlong` in the change of the surviving system with its positions and velocities held
fixed. -/
def internalAlong (s active : Finset ι) (m : ι → ℝ) (x v : ι → XYZ) (b : Basis) (t : ℝ) :=
  innerTide s (fun i => (m i:ℂ)) (directionsAt x b t) (directionsAt v b t)
    (directionsAt (planets active m x) b t) (directionsAt (rates active m x v) b t)
    (directionsAt (changes active m x v) b t)

theorem internal_self (s : Finset ι) (m : ι → ℝ) (x v : ι → XYZ) (b : Basis) (t : ℝ)
    (hm : mass s (fun i => (m i : ℂ)) ≠ 0) :
    internalAlong s s m x v b t = skyTide s m x v b t := by
  have ha := projected_balance s m x b t
  have hj := jerk_balance s m x v b t
  have hw := snap_balance s m x v b t
  rw [skyTide,resolve_system _ _ _ _ _ _ _ hm,internalAlong]
  unfold fourth directionsAt
  rw [ha,hj,hw]
  ring

/-- `recalculation` in the change of the surviving system with its positions and velocities held
fixed. -/
def recalculation (s full : Finset ι) (m : ι → ℝ) (x v : ι → XYZ) (b : Basis) (t : ℝ) :=
  let d := fun y => directionsAt y b t
  tidalChange s (fun i => (m i:ℂ)) (d x) (d v)
    (d (planets full m x)) (d (rates full m x v)) (d (changes full m x v))
    (d (planets s m x)) (d (rates s m x v)) (d (changes s m x v))

theorem changes_only (s full : Finset ι) (m : ι → ℝ) (x v : ι → XYZ) (b : Basis) (t : ℝ)
    (hm : mass s (fun i => (m i : ℂ)) ≠ 0) :
    internalAlong s full m x v b t - skyTide s m x v b t =
      recalculation s full m x v b t := by
  rw [← internal_self _ _ _ _ _ _ hm]
  exact tidal_change _ _ _ _ _ _ _ _ _ _

end QuantumLearning.Receiver.Grain.Field


end

end Papers.quantum_learning_and_measurement
