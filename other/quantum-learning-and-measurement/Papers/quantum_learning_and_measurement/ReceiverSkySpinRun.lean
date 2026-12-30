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

public import Papers.quantum_learning_and_measurement.ReceiverSkyBranchSegment

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A single qubit achieves the cubic with total charge three
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Receiver

variable {E : Type*}

theorem spin_run (r : E → ℝ) (w : ℝ) :
    Run E Qubit (fun x => spinState w (r x)) (fun x y => 3*|r x-r y|) := by
  have hu : ‖rotated (beta w)‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simp only [rotated,qubit_norm,ket_zero,ket_one,Complex.norm_real,Real.norm_eq_abs,
      sq_abs,Real.cos_sq_add_sin_sq,one_pow]
  have h₀ := Run.start (E:=E) _ hu
  have h₁ := charge_branch h₀ (fun x => 2*r x)
  have h₂ := Run.control (layerMix (Real.sin_sq_add_cos_sq (2*beta w))) h₁
  have h₃ := charge_branch h₂ r
  have h₄ := Run.control (layerMix (show splitFactor^2+splitFactor^2=1 by
    rw [split_sq];norm_num)) h₃
  refine Run.relax (fun x y => ?_) h₄
  rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

/-- `componentMap` in A single qubit achieves the cubic with total charge three. -/
def componentMap (i : Fin 2) : Qubit →ₗ[ℂ] ℂ where
  toFun v := v i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `countBasis` in A single qubit achieves the cubic with total charge three. -/
def countBasis : Instrument Qubit ℂ Bool where
  op j := if j then componentMap 1 else componentMap 0
  total x := by
    rw [Fintype.sum_bool,qubit_norm,add_comm]
    rfl

variable [NormedAddCommGroup E]

/-- `paid` is given by `∀ x y, 3*|r x-r y| ≤ ‖x-y‖`. -/
def paid (r : E → ℝ) := ∀ x y, 3*|r x-r y| ≤ ‖x-y‖

/-- `spinExperiment` is given by `experiment (Run.relax hr (spin_run r (crest a))) countBasis`. -/
def spinExperiment {r : E → ℝ} (hr : paid r) (a : ℝ) :=
  experiment (Run.relax hr (spin_run r (crest a))) countBasis

theorem spin_law {r : E → ℝ} (hr : paid r) (a : ℝ) (x : E) :
    (spinExperiment hr a).law x false = arcP a (tone (2*r x)) ∧
    (spinExperiment hr a).law x true = 1-arcP a (tone (2*r x)) := by
  have h : (spinExperiment hr a).law x false = arcP a (tone (2*r x)) :=
    spin_output a (r x)
  have hs := ((spinExperiment hr a).normalized x).2
  rw [Fintype.sum_bool,h] at hs
  exact ⟨h,eq_sub_of_add_eq hs⟩

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
