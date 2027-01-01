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

public import Papers.quantum_learning_and_measurement.LearnBridgeContinuousTheorem

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Distances for arbitrary collections of purified control policies
-/

open MeasureTheory Finset Filter
open scoped Topology
noncomputable section
namespace QuantumLearning.Control

open Spin Calibration

universe u

variable {a T δ ε : ℝ} {n p q : ℕ} {X : Type*}
variable {U V W : Device.{u} a} {M : X → Device.{u} a}
open Device
variable {D : Device.{u} a → Device.{u} a → ℝ}

namespace Policy

variable {P : Set Trial}

/-- `deviations` is given by `insert (0 : ℝ) ((fun S : Trial => |S.read T U.bath - S.read T
V.bath|) '' P)`. -/
def deviations (T : ℝ) (P : Set Trial) (U V : Device.{u} a) :=
  insert (0 : ℝ) ((fun S : Trial => |S.read T U.bath - S.read T V.bath|) '' P)

/-- `distinguish` is given by `sSup (deviations T P U V)`. -/
def distinguish (T : ℝ) (P : Set Trial) (U V : Device.{u} a) :=
  sSup (deviations T P U V)

theorem deviations_subset (T : ℝ) (P : Set Trial) (U V : Device.{u} a) :
    deviations T P U V ⊆ outcomes T U.bath V.bath := by
  rintro _ (rfl | ⟨S,_,rfl⟩)
  · exact Set.mem_insert _ _
  exact Or.inr ⟨S,rfl⟩

theorem deviations_bounded (ha : 0 < a) (hT : 0 ≤ T) (P : Set Trial) (U V : Device.{u} a) :
    BddAbove (deviations T P U V) :=
  (outcomes_bounded ha hT U.bath V.bath).mono (deviations_subset _ _ _ _)

theorem le_full (ha : 0 < a) (hT : 0 ≤ T) (P : Set Trial) (U V : Device.{u} a) :
    distinguish T P U V ≤ fullDist T U V :=
  csSup_le_csSup (outcomes_bounded ha hT U.bath V.bath) ⟨_,Set.mem_insert _ _⟩
    (deviations_subset _ _ _ _)

theorem nonneg (ha : 0 < a) (hT : 0 ≤ T) (P : Set Trial) (U V : Device.{u} a) :
    0 ≤ distinguish T P U V :=
  le_csSup (deviations_bounded ha hT P U V) (Set.mem_insert _ _)

theorem read_le (ha : 0 < a) (hT : 0 ≤ T) {S : Trial} (hs : S ∈ P) (U V : Device.{u} a) :
    |S.read T U.bath - S.read T V.bath| ≤ distinguish T P U V :=
  le_csSup (deviations_bounded ha hT P U V) (Or.inr ⟨S,hs,rfl⟩)

theorem symm (T : ℝ) (P : Set Trial) (U V : Device.{u} a) :
    distinguish T P U V = distinguish T P V U := by
  unfold distinguish deviations
  simp_rw [abs_sub_comm _ (Trial.read _ T V.bath)]

theorem triangle (ha : 0 < a) (hT : 0 ≤ T) (P : Set Trial) (U V W : Device.{u} a) :
    distinguish T P U W ≤ distinguish T P U V + distinguish T P V W := by
  refine csSup_le ⟨_,Set.mem_insert _ _⟩ ?_
  rintro _ (rfl | ⟨S,hs,rfl⟩)
  · exact add_nonneg (nonneg ha hT _ _ _) (nonneg ha hT _ _ _)
  exact (abs_sub_le _ _ _).trans (add_le_add
    (read_le ha hT hs U V) (read_le ha hT hs V W))

/-- `SpinComplete` is given by `∀ L : Plan 0 T, ∀ imag, (L.purify imag).trial ∈ P`. -/
def SpinComplete (T : ℝ) (P : Set Trial) :=
  ∀ L : Plan 0 T, ∀ imag, (L.purify imag).trial ∈ P

theorem operational (ha : 0 < a) (hT : 0 ≤ T) (hp : SpinComplete T P) :
    Operational T (a := a) (distinguish (a := a) T P) := by
  refine ⟨symm T P,triangle ha hT P,?_,le_full ha hT P⟩
  intro U V
  refine oneBit_le (nonneg ha hT P U V) ?_
  intro B
  rw [B.mixture U.bath ha.le,B.mixture V.bath ha.le]
  exact B.setting.plans.avg_bound fun L => read_le ha hT (hp L _) U V


end Policy
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
