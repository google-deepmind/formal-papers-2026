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

public import Papers.quantum_learning_and_measurement.StopBridgeCutsOrder

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}


namespace Cuts

variable {B C E : Type} [Fintype B] [Fintype C] [Fintype E]
  [DecidableEq B] [DecidableEq C] [DecidableEq E]
  {q : X → ℝ} {v : X → Col D} {u : Col D} {W : Matrix (D × E) B ℂ}
  {c S R k ε η : ℝ}

/-- `column` is given by `Matrix.of fun i _ => A i j`. -/
def column (A : Matrix B C ℂ) (j : C) : Col B := Matrix.of fun i _ => A i j

omit [Fintype B] [DecidableEq B] [DecidableEq C] in
theorem columns (A : Matrix B C ℂ) : A * Aᴴ = ∑ j, project (column A j) := by
  ext i j
  simp [project,column,Matrix.mul_apply,Matrix.sum_apply]

omit [DecidableEq B] [DecidableEq C] in
theorem trace_columns (A : Matrix B C ℂ) :
    (A * Aᴴ).trace = ∑ j, (weight (column A j) : ℂ) := by
  rw [columns,trace_sum]
  exact sum_congr rfl fun _ _ => Finite.outer_trace _

theorem trace_bound {A : Mat B} (h : A.PosSemidef) : A ≤ A.trace • (1:Mat B) := by
  obtain ⟨U,rfl⟩ := constant_square h
  rw [trace_columns,Finset.sum_smul,columns]
  exact sum_le_sum fun _ _ => project_bound _

omit [DecidableEq D] in
theorem partial_trace (hw : Wᴴ * W = 1) :
    (traceOut (W * Wᴴ)).PosSemidef ∧ (traceOut (W * Wᴴ)).trace = (dim B:ℂ) ∧
      traceOut (W * Wᴴ) ≤ (dim B:ℂ) • (1:Mat E) := by
  classical
  have hp := foldPSD (posSemidef_self_mul_conjTranspose W)
  have ht : (traceOut (W * Wᴴ)).trace = (dim B:ℂ) := by
    rw [foldTrace,trace_mul_comm,hw,trace_one,dim,Complex.ofReal_natCast]
  exact ⟨hp,ht,ht ▸ trace_bound hp⟩

omit [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E] in
theorem kronecker_sub (A : Mat D) (B C : Mat E) :
    A ⊗ₖ (B-C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext i j
  simp [mul_sub]

theorem partial_extended (hw : Wᴴ * W = 1) :
    ((1:Mat D) ⊗ₖ traceOut (W * Wᴴ)) ≤ (dim B:ℂ) • (1:Mat (D × E)) := by
  rw [Matrix.le_iff,← one_kronecker_one (m:=D) (n:=E),← kronecker_smul,← kronecker_sub]
  exact PosSemidef.kronecker PosSemidef.one (Matrix.le_iff.mp (partial_trace hw).2.2)

end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
