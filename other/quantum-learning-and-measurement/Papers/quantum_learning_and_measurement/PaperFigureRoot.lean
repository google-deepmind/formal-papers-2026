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

public import Papers.quantum_learning_and_measurement.StopBridgeFirstLimit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A checked integer square root for the placement recursion
-/

noncomputable section
namespace Phase.MemorySchedule.Timing.Figure

open Set Filter Topology
open Phase.MemorySchedule Phase.MemorySchedule.Timing
open scoped BigOperators

/-- `iterateRoot` is given by `(x + q/x)/2`. -/
def iterateRoot (q x : ℕ) := (x + q/x)/2

/-- `estimateRoot` in A checked integer square root for the placement recursion. -/
def estimateRoot (q x : ℕ) :=
  let a := iterateRoot q x
  let b := iterateRoot q a
  let c := iterateRoot q b
  let d := iterateRoot q c
  let e := iterateRoot q d
  let f := iterateRoot q e
  if f*f ≤ q then f else f-1

/-- `checkedRoot` in A checked integer square root for the placement recursion. -/
def checkedRoot (q x : ℕ) :=
  let v := estimateRoot q x
  if v*v ≤ q ∧ q < (v+1)*(v+1) then v else Nat.sqrt q

lemma checkedRoot_bounds (q x : ℕ) :
    checkedRoot q x * checkedRoot q x ≤ q ∧
      q < (checkedRoot q x + 1)*(checkedRoot q x + 1) := by
  unfold checkedRoot
  dsimp only
  split
  next he => exact he
  exact ⟨Nat.sqrt_le _,Nat.lt_succ_sqrt _⟩

/-- `mesh` is given by `10^9`. -/
def mesh : ℕ := 10^9

/-- `stepRad` is given by `u*u + ((a+1)*500000000)*u + ((a+1)*mesh)*((a+1)*mesh)`. -/
def stepRad (u a : ℕ) :=
  u*u + ((a+1)*500000000)*u + ((a+1)*mesh)*((a+1)*mesh)
/-- `progress` is given by `checkedRoot (stepRad u a) (u + (a+1)*mesh)`. -/
def progress (u a : ℕ) :=
  checkedRoot (stepRad u a) (u + (a+1)*mesh)

lemma mesh_pos : 0 < mesh := by decide

lemma progress_bounds (u a : ℕ) :
    progress u a * progress u a ≤ stepRad u a ∧
    stepRad u a < (progress u a + 1)*(progress u a + 1) :=
  checkedRoot_bounds _ _

lemma progress_initial (a : ℕ) : progress 0 a = (a+1)*mesh := by
  obtain ⟨hl,hu⟩ := progress_bounds 0 a
  simp only [stepRad,mul_zero,zero_add] at hl hu
  apply le_antisymm
  · by_contra! h
    exact hl.not_gt (Nat.mul_self_lt_mul_self h)
  by_contra! h
  exact hu.not_ge (Nat.mul_self_le_mul_self h)
end Phase.MemorySchedule.Timing.Figure

end

end Papers.quantum_learning_and_measurement
