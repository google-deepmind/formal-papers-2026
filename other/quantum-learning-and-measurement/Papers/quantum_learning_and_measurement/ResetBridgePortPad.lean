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

public import Papers.quantum_learning_and_measurement.ResetBridgePortSignal

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}

namespace Compete

open QuantumLearning.CombFactor
open scoped Kronecker

variable {F : ℝ → Mat n} {H K A B U : Mat n} {u : ℂ}
variable {P : List Port} {a : Port} {s r : ℝ}
variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
variable {i j : O}

omit [Nonempty n] in
omit [DecidableEq n] [Fintype n] in
lemma carry_block [Finite n] (O : Type) [DecidableEq O] [Finite O]
    (h : (fromBlocks H Z Zᴴ K).PosSemidef) :
    (fromBlocks (carry O H) (carry O Z) (carry O Z)ᴴ (carry O K)).PosSemidef := by
  classical
  let _ := Fintype.ofFinite O
  let _ := Fintype.ofFinite n
  let f : (O × n) ⊕ (O × n) → O × (n ⊕ n) :=
    Sum.elim (fun i => (i.1,Sum.inl i.2)) (fun j => (j.1,Sum.inr j.2))
  rw [carry_adjoint]
  convert (liftPSD (B := O) h).submatrix f using 1
  ext i j
  cases i <;> cases j <;> rfl

omit [Nonempty n] in
omit [DecidableEq n] [Fintype n] in
lemma dilute_block [Finite n] (O : Type) [DecidableEq O] [Fintype O]
    (h : (fromBlocks H Z Zᴴ K).PosSemidef) :
    (fromBlocks (dilute O H) (dilute O Z) (dilute O Z)ᴴ (dilute O K)).PosSemidef := by
  classical
  let _ := Fintype.ofFinite n
  unfold dilute
  rw [conjTranspose_smul,star_trivial,← fromBlocks_smul]
  exact (carry_block O h).smul (by positivity)

/-- `padMap` in the companion construction. -/
def padMap (O : Type) [DecidableEq O] : Mat n →ₗ[ℝ] Mat (O × n) where
  toFun X := carry O X
  map_add' _ _ := Matrix.kronecker_add _ _ _
  map_smul' c X := Matrix.kronecker_smul c _ X

omit [Nonempty n] in
theorem CanonRotor.extend (h : CanonRotor V F)
    (hi : Fintype.card I ≠ 0) (ho : Fintype.card O ≠ 0) :
    CanonRotor (stepSpace V O I) (fun t => carry O (carry I (F t))) := by
  refine ⟨⟨fun t => carry_step (h.physical t) I O,fun L =>
    h.coeff ((L.comp (padMap O)).comp (padMap I))⟩,?_⟩
  obtain ⟨E,G,Z,he,hg,hz,hr⟩ := h.phase
  refine ⟨_,_,_,he.dilute_step hi ho,hg.dilute_step hi ho,
    dilute_block O (dilute_block I hz),fun t => ?_⟩
  rw [dilute_trace ho,dilute_trace hi,hr]

end Compete
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
