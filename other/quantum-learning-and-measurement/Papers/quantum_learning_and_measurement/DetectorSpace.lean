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

public import Papers.quantum_learning_and_measurement.BandMeasurement
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! One frequency-sensitive auxiliary level and a fixed finite measurement. -/

noncomputable section
open Complex Real Filter Set Metric Topology
open scoped InnerProductSpace
namespace QuantumLearning.Band.Register

variable {ι : Type*} [Fintype ι]
/-- Abbreviation for `EuclideanSpace ℂ ι`. -/
abbrev RegisterSpace (ι : Type*) := EuclideanSpace ℂ ι
/-- Abbreviation for `EuclideanSpace ℂ (Option ι)`. -/
abbrev DeviceSpace (ι : Type*) := EuclideanSpace ℂ (Option ι)
/-- Abbreviation for `EuclideanSpace ℂ Bool`. -/
abbrev Branch := EuclideanSpace ℂ Bool

/-- `includeLinear` in the companion construction. -/
def includeLinear : RegisterSpace ι →ₗ[ℂ] DeviceSpace ι where
  toFun v := WithLp.toLp 2 (Option.elim · 0 (fun i => v i))
  map_add' x y := by
    ext i
    cases i <;> simp
  map_smul' r x := by
    ext i
    cases i <;> simp

lemma includeInner (v u : RegisterSpace ι) :
    ⟪includeLinear v,includeLinear u⟫_ℂ = ⟪v,u⟫_ℂ := by
  simp [PiLp.inner_apply,Fintype.sum_option,includeLinear]

/-- `embed` in the companion construction. -/
def embed : RegisterSpace ι →ₗᵢ[ℂ] DeviceSpace ι :=
  ⟨includeLinear (ι := ι),fun x => by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [EuclideanSpace.norm_sq_eq,includeLinear,Fintype.sum_option]⟩

@[simp] theorem embed_none (v : RegisterSpace ι) : embed v none = 0 := rfl
@[simp] theorem embed_some (v : RegisterSpace ι) (j : ι) : embed v (some j) = v j := rfl

open scoped Classical in
/-- `level` is given by `EuclideanSpace.single none 1`. -/
def level (ι : Type*) : DeviceSpace ι := EuclideanSpace.single none 1

theorem level_unit : ‖level ι‖ = 1 := by
  classical
  simp [level]

theorem level_left (v : RegisterSpace ι) : ⟪level ι,embed v⟫_ℂ = 0 := by
  classical
  simp [level,EuclideanSpace.inner_single_left]

theorem level_right (v : RegisterSpace ι) : ⟪embed v,level ι⟫_ℂ = 0 := by
  classical
  simp [level,EuclideanSpace.inner_single_right]

variable [DecidableEq ι]

/-- `portLinear` has type `DeviceSpace ι →ₗ[ℂ] Branch` in the companion construction. -/
def portLinear (j i : ι) : DeviceSpace ι →ₗ[ℂ] Branch where
  toFun v := WithLp.toLp 2 (fun b : Bool => if b then v (some i) else if i = j then v none else 0)
  map_add' x y := by
    ext b
    cases b <;> by_cases h : i = j <;> simp [h]
  map_smul' r x := by
    ext b
    cases b <;> by_cases h : i = j <;> simp [h]

/-- `port` is given by `(portLinear j i).toContinuousLinearMap`. -/
def port (j i : ι) := (portLinear j i).toContinuousLinearMap

lemma port_inner (j i : ι) (u v : DeviceSpace ι) :
    ⟪port j i u,port j i v⟫_ℂ =
      ⟪u (some i),v (some i)⟫_ℂ + if i = j then ⟪u none,v none⟫_ℂ else 0 := by
  by_cases h : i = j <;> simp [PiLp.inner_apply,port,portLinear ,h]

theorem complete (j : ι) : Instrument (port j) where
  complete u v := by
    simp only [port_inner,Finset.sum_add_distrib]
    rw [PiLp.inner_apply,Fintype.sum_option]
    simp [add_comm]

theorem port_embedded (j : ι) (v : RegisterSpace ι) (i : ι) :
    law (port j) (embed v) i = normSq (v i) := by
  simp [law,EuclideanSpace.norm_sq_eq,port,portLinear ,
    Complex.normSq_eq_norm_sq]

end QuantumLearning.Band.Register
end

end Papers.quantum_learning_and_measurement
