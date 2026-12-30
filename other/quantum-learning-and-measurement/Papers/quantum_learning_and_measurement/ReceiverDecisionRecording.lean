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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionInstrument
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Retaining the visible and unobserved Kraus labels coherently
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Confined

open Set Filter Topology
open scoped ComplexConjugate Real Topology

open scoped InnerProductSpace

variable {Y J H F : Type*} [Fintype Y] [Fintype J]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Abbreviation for `PiLp 2 (fun _ : Y => F)`. -/
abbrev Register (Y F : Type*) :=
  PiLp 2 (fun _ : Y => F)

/-- `stack` in retaining the visible and unobserved Kraus labels coherently. -/
def stack (M : Y → H →ₗ[ℂ] F) : H →ₗ[ℂ] Register Y F where
  toFun u := WithLp.toLp 2 (fun y => M y u)
  map_add' v u := by
    apply PiLp.ext
    intro y
    exact map_add (M y) v u
  map_smul' c u := by
    apply PiLp.ext
    intro y
    exact map_smul (M y) c u

lemma stack_norm (M : Y → H →ₗ[ℂ] F) (u : H) :
    ‖stack M u‖^2 = ∑ y, ‖M y u‖^2 := PiLp.norm_sq_eq_of_L2 _ _

/-- `retain` in retaining the visible and unobserved Kraus labels coherently. -/
def retain (M : Instrument H F Y) : H →ₗᵢ[ℂ] Register Y F where
  toLinearMap := stack M.op
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact (stack_norm M.op v).trans (M.total v)

variable [CompleteSpace H] [CompleteSpace F]
variable (K : Y → J → H →L[ℂ] F)

/-- `complete` is given by `∀ v, ∑ y, ∑ j, (K y j).adjoint (K y j v) = v`. -/
def complete : Prop :=
  ∀ v, ∑ y, ∑ j, (K y j).adjoint (K y j v) = v

lemma kraus_total (hk : complete K) (u : H) :
    (∑ y, ∑ j, ‖K y j u‖^2) = ‖u‖^2 := by
  have he := congrArg (fun v => ⟪u,v⟫_ℂ) (hk u)
  simp only [inner_sum,ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K] at he
  exact_mod_cast he

/-- `kraus` in retaining the visible and unobserved Kraus labels coherently. -/
def kraus (hk : complete K) : Instrument H (Register J F) Y where
  op y := stack (fun j => (K y j).toLinearMap)
  total u := by
    simp only [stack_norm]
    exact kraus_total K hk u

theorem coherent_record (hk : complete K) :
    ∃ U : H →ₗᵢ[ℂ] Register Y (Register J F), ∀ u,
      (∀ y j, U u y j = K y j u) ∧ (∀ y, ‖U u y‖^2 = ∑ j, ‖K y j u‖^2) := by
  refine ⟨retain (kraus K hk), fun u => ⟨fun _ _ => rfl,fun y => ?_⟩⟩
  exact stack_norm (fun j => (K y j).toLinearMap) u

end QuantumLearning.Receiver.Decision.Confined


end

end Papers.quantum_learning_and_measurement
