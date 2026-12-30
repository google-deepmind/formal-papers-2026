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

public import Papers.quantum_learning_and_measurement.StopBridgeSlotChannel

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

variable {U : Mat D} {F : Operation (Slots m D) B} {H : B → Mat (Slots m D)}

/-- `asChannel` in the companion construction. -/
def asChannel (B : Type) : Operation B (B × Unit) where
  toFun X := X.submatrix Prod.fst Prod.fst
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype B] [DecidableEq B] in
theorem asChannel_source (X : Mat B) : source (asChannel B X) = X := rfl

omit [Fintype B] [DecidableEq B] in
theorem asChannel_complete (B : Type) : Complete (asChannel B) := by
  intro R _ _ X hx
  exact hx.submatrix (fun i : R × B × Unit => (i.1,i.2.1))

omit [DecidableEq B] in
omit [DecidableEq A] [Fintype A] [Fintype B] in
theorem Complete.matrix [Finite A] [Finite B] {G : Operation A B} (hG : Complete G)
    {X : Mat A} (hx : X.PosSemidef) : (G X).PosSemidef := by
  classical
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  classical
  obtain ⟨P,rfl⟩ := kraus hG.positive
  rw [applyK_eval]
  exact Matrix.posSemidef_sum _ (fun _ _ => hx.mul_mul_conjTranspose_same _)

/-- Fields of `StateExperiment` for the companion construction: `complete`, `mass`. -/
structure StateExperiment (F : Operation (Slots m D) B) : Prop where
  /-- `StateExperiment.complete` has type `Complete F`. -/
  complete : Complete F
  /-- `StateExperiment.mass` has type `∀ C : Fin m → Mat (D × D), (∀ i, Channel (C i)) → (F
  (tensor C)).trace = 1`. -/
  mass : ∀ C : Fin m → Mat (D × D), (∀ i, Channel (C i)) → (F (tensor C)).trace = 1

omit [DecidableEq B] in
theorem StateExperiment.experiment (hf : StateExperiment F) :
    Experiment ((asChannel B).comp F) := by
  classical
  refine ⟨(asChannel_complete B).comp hf.complete,fun C hc => (valid_iff _).mpr ⟨?_,?_⟩⟩
  · exact (hf.complete.matrix (tensor_psd C fun i => (hc i).1)).submatrix _
  ext i j
  rw [Matrix.one_apply,ite_eq_left (Subsingleton.elim _ _)]
  exact hf.mass C hc

omit [DecidableEq B] in
theorem StateExperiment.simulator (hf : StateExperiment F) (hm : 0 < m) (hu : Uᴴ * U = 1) :
    ∃ S : Simulator D Unit B, Fintype.card S.R ≤ Fintype.card D ∧
      (∀ C : Mat (D × D), source (S.transform C) =
        (m:ℂ)⁻¹ • ∑ i : Fin m, F (tensor (Function.update (fun _ => choiOp U) i C))) ∧
      Matches U (source ∘ S.install m U) (original F) := by
  classical
  obtain ⟨S,hr,_,hs⟩ := hf.experiment.simulator hm hu
  rw [Fintype.card_unit,mul_one] at hr
  refine ⟨S,hr,fun C => ?_,through (simultaneous hs hm hu).1 source⟩
  rw [hs,average_apply,map_smul,map_sum]
  simp only [LinearMap.comp_apply,asChannel_source]

end Phase.Radius.Slot
end

end Papers.quantum_learning_and_measurement
