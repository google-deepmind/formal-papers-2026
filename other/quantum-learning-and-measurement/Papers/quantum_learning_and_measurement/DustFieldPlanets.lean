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

public import Papers.quantum_learning_and_measurement.DustFieldForce

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Motion of a finite system of point masses away from collisions
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Field

open Set Filter Topology
open scoped ComplexConjugate


variable {ι : Type*} [DecidableEq ι]

/-- `planets` is given by `fun k t => ∑ j ∈ bodies.erase i, force (m j) (x j - x i) k t`. -/
def planets (bodies : Finset ι) (m : ι → ℝ) (x : ι → XYZ) (i : ι) : XYZ :=
  fun k t => ∑ j ∈ bodies.erase i, force (m j) (x j - x i) k t

/-- `rates` is given by `fun k t => ∑ j ∈ bodies.erase i, jerk (m j) (x j - x i) (v j - v i) k t`.
-/
def rates (bodies : Finset ι) (m : ι → ℝ) (x v : ι → XYZ) (i : ι) : XYZ :=
  fun k t => ∑ j ∈ bodies.erase i, jerk (m j) (x j - x i) (v j - v i) k t

/-- `changes` is given by `fun k t => ∑ j ∈ bodies.erase i, snap (m j) (x j - x i) (v j - v i)
(planets bodies m x j - planets bodies m x i) k t`. -/
def changes (bodies : Finset ι) (m : ι → ℝ) (x v : ι → XYZ) (i : ι) : XYZ :=
  fun k t => ∑ j ∈ bodies.erase i,
    snap (m j) (x j - x i) (v j - v i) (planets bodies m x j - planets bodies m x i) k t

/-- Fields of `Dynamics` for motion of a finite system of point masses away from collisions:
`position`, `velocity`, `apart`. -/
structure Dynamics (bodies : Finset ι) (m : ι → ℝ) (x v : ι → XYZ) (t : ℝ) : Prop where
  /-- `Dynamics.position` has type `∀ i ∈ bodies, Moves (x i) (v i) t`. -/
  position : ∀ i ∈ bodies, Moves (x i) (v i) t
  /-- `Dynamics.velocity` has type `∀ i ∈ bodies, Moves (v i) (planets bodies m x i) t`. -/
  velocity : ∀ i ∈ bodies, Moves (v i) (planets bodies m x i) t
  /-- `Dynamics.apart` has type `∀ i ∈ bodies, ∀ j ∈ bodies.erase i, ∃ k, (x j-x i) k t ≠ 0`. -/
  apart : ∀ i ∈ bodies, ∀ j ∈ bodies.erase i, ∃ k, (x j-x i) k t ≠ 0

variable {bodies : Finset ι} {m : ι → ℝ} {x v : ι → XYZ} {t : ℝ}

theorem derivatives (h : Dynamics bodies m x v t) {i : ι} (hi : i ∈ bodies) :
    Moves (planets bodies m x i) (rates bodies m x v i) t ∧
    Moves (rates bodies m x v i) (changes bodies m x v i) t := by
  have chain (j : ι) (hj : j ∈ bodies.erase i) :=
    force_laws (m j)
      (relative (h.position j (Finset.mem_of_mem_erase hj)) (h.position i hi))
      (relative (h.velocity j (Finset.mem_of_mem_erase hj)) (h.velocity i hi))
      (h.apart i hi j hj)
  exact ⟨fun k => HasDerivAt.fun_sum (fun j hj => (chain j hj).1 k),
    fun k => HasDerivAt.fun_sum (fun j hj => (chain j hj).2 k)⟩

end QuantumLearning.Receiver.Grain.Field


end

end Papers.quantum_learning_and_measurement
