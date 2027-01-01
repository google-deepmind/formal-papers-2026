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

public import Papers.quantum_learning_and_measurement.StopBridgeSlotAverage

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Radius.Slot
open Phase.UnitaryMemory Phase.Operations

variable {D A B R κ η ω ι : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ι] [DecidableEq ι]
  {m n j : ℕ}

variable {U : Mat D} {F : Operation (Slots m D) (B × A)}

/-- Fields of `Experiment` for the companion construction: `complete`, `normalized`. -/
structure Experiment (F : Operation (Slots m D) (B × A)) : Prop where
  /-- `Experiment.complete` has type `Complete F`. -/
  complete : Complete F
  /-- `Experiment.normalized` has type `∀ C : Fin m → Mat (D × D), (∀ i, Channel (C i)) → Valid
  (F (tensor C))`. -/
  normalized : ∀ C : Fin m → Mat (D × D), (∀ i, Channel (C i)) → Valid (F (tensor C))

omit [Fintype A] [DecidableEq B] in
theorem Experiment.preserves (hf : Experiment F) (hm : 0 < m) (hu : Uᴴ * U = 1) :
    Preserves (average U F) := by
  intro C hc
  have h (i : Fin m) : Valid (F (tensor (Function.update (fun _ => choiOp U) i C))) := by
    apply hf.normalized
    intro j
    by_cases hj : j = i
    · rw [hj,Function.update_self]
      exact hc
    rw [Function.update_of_ne hj]
    exact unitary_channel _ hu
  have ht (i : Fin m) : marginal B A (F (tensor (Function.update (fun _ => choiOp U) i C))) =
      1 := by
    classical
    obtain ⟨_,_,P,hp,he⟩ := h i
    rw [← he,marginal_operator,hp]
  rw [average_apply,map_smul,map_sum]
  simp only [ht]
  exact matrixMean_const hm (1:Mat A)

omit [DecidableEq B] in
theorem Experiment.simulator (hf : Experiment F) (hm : 0 < m) (hu : Uᴴ * U = 1) :
    ∃ S : Simulator D A B, Fintype.card S.R ≤ Fintype.card D * Fintype.card A ∧
      Minimal S.prep ∧ S.transform = average U F := by
  classical
  exact machine (hf.complete.average U) (hf.preserves hm hu)

omit [DecidableEq B] in
theorem Experiment.literal (hf : Experiment F) (hm : 0 < m) (hu : Uᴴ * U = 1) :
    ∃ S : Simulator D A B, Fintype.card S.R ≤ Fintype.card D * Fintype.card A ∧
      ∀ X : Mat (D × D), S.transform X =
        (m:ℂ)⁻¹ • ∑ i : Fin m, F (tensor (Function.update (fun _ => choiOp U) i X)) := by
  classical
  obtain ⟨S,hr,_,he⟩ := hf.simulator hm hu
  exact ⟨S,hr,fun X => by rw [he,average_apply]⟩

end Phase.Radius.Slot
end

end Papers.quantum_learning_and_measurement
