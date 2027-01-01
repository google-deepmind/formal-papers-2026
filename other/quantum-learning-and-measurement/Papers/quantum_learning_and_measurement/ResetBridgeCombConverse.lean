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

public import Papers.quantum_learning_and_measurement.ResetBridgeCombInstrument

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Pulling the final operation back to the process matrix
-/

open Matrix Phase Phase.Metrology QuantumLearning.CombFactor
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder Kronecker ComplexConjugate

noncomputable section
namespace QuantumLearning.Reset.Ports

variable {P : List Port} {p : Port} {X : Sq P ℂ}

open QuantumLearning.Block.Last

variable {n k Ω : Type} [Fintype n] [DecidableEq n]
  [Fintype k] [DecidableEq k] [Fintype Ω]
  {K W : Ω → k × n → Matrix k n ℂ} {L : Mat n}
  {φ : Ω → Mat n →ₗ[ℂ] Mat k}


open Testing

variable {D : Type} [Fintype D]

/-- `path` is given by `∑ d, oneKraus (J d)`. -/
def path (J : D → Matrix k n ℂ) := ∑ d, oneKraus (J d)

omit [Fintype k] [DecidableEq k] [DecidableEq n] in
theorem path_eq (J : D → Matrix k n ℂ) (X : Mat n) : path J X = instrument J X := by
  simp only [path,LinearMap.sum_apply,oneKraus,LinearMap.coe_mk,AddHom.coe_mk,instrument]

omit [Fintype k] [DecidableEq k] [DecidableEq n] in
theorem path_cp (J : D → Matrix k n ℂ) : CP (path J) := by
  intro R _ _ X hx
  have : amplify (path J) X = ∑ d, amplify (oneKraus (J d)) X := by
    ext i j
    simp only [amplify,path,LinearMap.sum_apply,of_apply,Matrix.sum_apply]
  rw [this]
  exact Finset.sum_nonneg (fun i _ => oneKraus_cp (J i) R X hx)

variable {G : Register}

/-- `branch` is given by `path (fun d => J d * normalizedWires T)`. -/
def branch (T : Tester P G) (J : D → Matrix k G ℂ) :=
  path (fun d => J d * normalizedWires T)

omit [Fintype k] [DecidableEq k] in
theorem branch_eq (T : Tester P G) (J : D → Matrix k G ℂ) (X : Sq P ℂ) :
    branch T J X = instrument J (normalizedWires T * X * (normalizedWires T)ᴴ) := by
  rw [branch,path_eq]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [conjTranspose_mul]
  simp only [Matrix.mul_assoc]

omit [Fintype k] [DecidableEq k] in
theorem physical_output (T : Tester P G) (J : D → Matrix k G ℂ)
    (ho : outputDim P ≠ 0) (c : Circuit P) (z : ℂ) :
    branch T J (c.scaled z) = instrument J (T.run c z * (T.run c z)ᴴ) := by
  rw [branch_eq,output_eq _ ho]

omit [DecidableEq k] in
theorem physical_rule (T : Tester P G) (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0)
    (W : Ω → k × G → Matrix k G ℂ) (hw : sumEffect W = 1) :
    Instrument (Causal P) (fun y => branch T (W y)) := by
  refine ⟨fun _ => path_cp _,fun X hx => ?_⟩
  simp only [branch_eq]
  rw [← effect_trace,hw,Matrix.one_mul,trace_mul_cycle,
    normalization,trace_mul_comm]
  exact (T.portTester ha ho).2 X hx.affine

omit [DecidableEq k] in
theorem instrument_iff {φ : Ω → Sq P ℂ →ₗ[ℂ] Mat k}
    (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0) :
    Instrument (Causal P) φ ↔
    ∃ (T : Tester P (history P)) (W : Ω → k × history P → Matrix k (history P) ℂ),
      sumEffect W = 1 ∧ φ = fun y => branch T (W y) := by
  classical
  constructor
  · intro h
    obtain ⟨hΩ,hk⟩ := h.nonempty ((Causal.iff_affine ha ho).mpr (proc_one _))
    obtain ⟨F,hf,ht,hL⟩ := h.total
    obtain ⟨T,hT⟩ := filters ha ho (F:=F) ⟨hf,fun X hx =>
      by rw [trace_mul_comm,ht X ((Causal.iff_affine ha ho).mpr hx)]⟩
    obtain ⟨W,hw,hW⟩ := hL _ hT hΩ hk
    refine ⟨T,W,hw,funext fun y => LinearMap.ext fun X => ?_⟩
    rw [branch_eq,hW]
  · rintro ⟨T,W,hw,rfl⟩
    exact physical_rule T ha ho W hw

end QuantumLearning.Reset.Ports

end

end Papers.quantum_learning_and_measurement
