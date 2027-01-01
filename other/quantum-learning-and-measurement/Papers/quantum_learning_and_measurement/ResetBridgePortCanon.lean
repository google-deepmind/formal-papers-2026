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

public import Papers.quantum_learning_and_measurement.ResetBridgePortTurn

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

/-- Fields of `Canon` for the companion construction: `positive`, `total`, `kill`. -/
structure Canon (V : Submodule ℝ (Mat n)) (H : Mat n) : Prop where
  /-- `Canon.positive` has type `H.PosSemidef`. -/
  positive : H.PosSemidef
  /-- `Canon.total` has type `H.trace = 1`. -/
  total : H.trace = 1
  /-- `Canon.kill` has type `∀ D ∈ V, (D*H).trace = 0`. -/
  kill : ∀ D ∈ V, (D*H).trace = 0

omit [Nonempty n] in
lemma Canon.test (h : Canon V H) : tester V H := by
  refine ⟨h.positive,fun X hx => ?_⟩
  have ht := h.kill _ hx.2
  rwa [Matrix.sub_mul,Matrix.one_mul,trace_sub,h.total,sub_eq_zero] at ht

lemma canon_uniform (hv : ∀ D ∈ V, D.trace = 0) :
    Canon V ((Fintype.card n:ℝ)⁻¹ • (1 : Mat n)) := by
  refine ⟨PosSemidef.one.smul (by positivity),?_,fun D hd => ?_⟩
  · rw [trace_smul,trace_one,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  · rw [Matrix.mul_smul,Matrix.mul_one,trace_smul,hv D hd,smul_zero]

/-- `dilute` is given by `(Fintype.card O:ℝ)⁻¹ • carry O X`. -/
def dilute (O : Type) [Fintype O] [DecidableEq O] (X : Mat n) :=
  (Fintype.card O:ℝ)⁻¹ • carry O X

omit [Nonempty n] [Fintype n] [DecidableEq n] in
lemma fold_dilute (h : Fintype.card O ≠ 0) (X : Mat n) :
    traceOut (dilute O X) = X := by
  rw [dilute,← Complex.coe_smul,Complex.ofReal_inv,Complex.ofReal_natCast,traceOut_smul,foldCarry,
    inv_smul_smul₀ (Nat.cast_ne_zero.mpr h)]

omit [Nonempty n] in
omit [DecidableEq n] [Fintype n] in
lemma dilute_psd [Finite n] (O : Type) [Fintype O] [DecidableEq O] (hx : X.PosSemidef) :
    (dilute O X).PosSemidef := by
  classical
  let _ := Fintype.ofFinite n
  exact (liftPSD hx).smul (by positivity)

omit [Nonempty n] [Fintype n] [DecidableEq n] in
lemma dilute_scale (O : Type) [Fintype O] [DecidableEq O] (r : ℝ) (X : Mat n) :
    dilute O (r • X) = (r/(Fintype.card O:ℝ)) • carry O X := by
  rw [dilute,← Complex.coe_smul r,carry_smul,Complex.coe_smul,
    smul_smul,div_eq_mul_inv,mul_comm]

omit [Nonempty n] [DecidableEq n] in
lemma dilute_trace (h : Fintype.card O ≠ 0) (X Y : Mat n) :
    (carry O X * dilute O Y).trace = (X*Y).trace := by
  rw [trace_carry_mul,fold_dilute h]

end Compete
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
