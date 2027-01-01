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

public import Papers.quantum_learning_and_measurement.ResetBridgePortStep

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

/-- `Marked` is given by `∃ (A B U : Mat n) (r : ℝ), Tracks A B U ∧ 0 ≤ r ∧ Canon V (r • A) ∧
Canon V (r • B)`. -/
def Marked (V : Submodule ℝ (Mat n)) : Prop :=
  ∃ (A B U : Mat n) (r : ℝ), Tracks A B U ∧ 0 ≤ r ∧ Canon V (r • A) ∧ Canon V (r • B)

/-- `Taps` is given by `∃ (A B U : Mat (I × n)) (r : ℝ), Tracks A B U ∧ 0 ≤ r ∧ Canon V (traceOut
(r • A)) ∧ Canon V (traceOut (r • B))`. -/
def Taps (V : Submodule ℝ (Mat n)) (I : Type) [Fintype I] : Prop :=
  ∃ (A B U : Mat (I × n)) (r : ℝ), Tracks A B U ∧ 0 ≤ r ∧
    Canon V (traceOut (r • A)) ∧ Canon V (traceOut (r • B))

omit [Nonempty n] [DecidableEq n] in
omit [DecidableEq I] in
theorem Marked.more (h : Marked V) (hi : Fintype.card I ≠ 0) : Taps V I := by
  classical
  obtain ⟨A,B,U,r,h,hr,ha,hb⟩ := h
  refine ⟨_,_,_, r/Fintype.card I,h.carry I,by positivity,?_,?_⟩
  · rwa [← dilute_scale,fold_dilute hi]
  · rwa [← dilute_scale,fold_dilute hi]

omit [Nonempty n] in
omit [DecidableEq O] [DecidableEq n] in
theorem Taps.receive (h : Taps V I) (ho : Fintype.card O ≠ 0) :
    Marked (stepSpace V O I) := by
  classical
  obtain ⟨A,B,U,r,h,hr,ha,hb⟩ := h
  refine ⟨_,_,_,r/Fintype.card O,h.carry O,by positivity,?_,?_⟩
  · rw [← dilute_scale]
    exact canon_step (h.left.smul hr) ha ho
  · rw [← dilute_scale]
    exact canon_step (h.right.smul hr) hb ho

omit [DecidableEq I] [DecidableEq n] in
theorem fresh_taps (h : 1 < Fintype.card I) (hv : ∀ D ∈ V, D.trace = 0) : Taps V I := by
  classical
  obtain ⟨i,j,hij⟩ := Fintype.one_lt_card_iff.mp h
  let r := (Fintype.card n:ℝ)⁻¹
  have he (a : I) : traceOut (r • (atom a a ⊗ₖ (1:Mat n))) = r • (1:Mat n) := by
    rw [← Complex.coe_smul,traceOut_smul,atom_input,Complex.coe_smul]
  exact ⟨_,_,_,r,tracks_basis hij n,by unfold r; positivity,
    by rw [he];exact canon_uniform hv,
    by rw [he];exact canon_uniform hv⟩

end Compete
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
