/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.MarginalEigenbases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The classical-label state of Proposition 23

Adapted from the author's Lean companion for arXiv:2611.30220v1. The signal columns are
unnormalized. Each has squared norm five, so the prior of one half gives a factor of one tenth.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.QuantumCounterexample

open Matrix DeterminantComparison
open scoped BigOperators ComplexOrder

local notation "conjTwo" => (map_ofNat (starRingEnd ℂ) 2)

/-- Computational basis of a single qubit. -/
abbrev Bit := Fin 2

/-- Basis of the three registers, with the classical label first. -/
abbrev ABC := (Bit × Bit) × Bit

/-- Unnormalized signal columns with amplitudes `(2, 0, 0, 1)` and `(1, 0, 0, 2)`. -/
@[expose] def signals : Matrix (Bit × Bit) Bit ℂ := fun (b, c) a ↦
  if b = c then (if b = a then 2 else 1) else 0

/-- Attach a distinct computational-basis label to each signal column. -/
@[expose] def labelled : Matrix ABC Bit ℂ := fun ((a, b), c) j ↦
  if a = j then signals (b, c) j else 0

/-- Sum of the two column outer products with the common weight `1/10`. -/
@[expose] def mixture {D : Type*} (V : Matrix D Bit ℂ) : Matrix D D ℂ :=
  (1 / 10 : ℝ) • (V * V.conjTranspose)

/-- Joint density matrix of the two equally likely pure signals and their classical labels. -/
@[expose] def state : Matrix ABC ABC ℂ := mixture labelled

theorem state_is_density : state.PosSemidef ∧ state.trace = 1 := by
  constructor
  · exact (Matrix.posSemidef_self_mul_conjTranspose labelled).smul
      (by norm_num : (0 : ℝ) ≤ 1 / 10)
  · norm_num [state, Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two, mixture,
      labelled, signals, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.real_smul, conjTwo]

/-- In the computational basis the diagonal label blocks are the two
rank-one signal matrices with the common factor 1/10. -/
theorem state_entries (a d : Bit) (u v : Bit × Bit) :
    state ((a, u.1), u.2) ((d, v.1), v.2) =
      if a = d then (1 / 10 : ℂ) * signals u a * star (signals v a) else 0 := by
  change mixture labelled ((a, u.1), u.2) ((d, v.1), v.2) = _
  fin_cases a <;> fin_cases d <;>
    simp [mixture, labelled, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.real_smul, mul_assoc]

/-- Marginal on the classical label and the first signal qubit. -/
@[expose] def stateAB := partialTraceRight state

/-- Middle-qubit marginal. -/
@[expose] def stateB := partialTraceLeft stateAB

/-- Signal-pair marginal obtained by tracing out the classical label. -/
@[expose] def stateBC := partialTraceLeft (state.submatrix (Equiv.prodAssoc Bit Bit Bit).symm
  (Equiv.prodAssoc Bit Bit Bit).symm)

/-- Probabilities on the diagonal of the first two registers. -/
@[expose] def abWeight : Bit × Bit → ℝ := fun (a, b) ↦ if a = b then 2 / 5 else 1 / 10

/-- The marginals here are obtained by partial trace of the joint state. -/
theorem marginal_matrices :
    stateAB = diagonal (fun i ↦ (abWeight i : ℂ)) ∧
    stateB = diagonal (fun _ ↦ (1 / 2 : ℂ)) ∧
    stateBC = mixture signals := by
  have hab : partialTraceRight (mixture labelled) = diagonal (fun i ↦ (abWeight i : ℂ)) := by
    ext ⟨a, b⟩ ⟨j, k⟩
    fin_cases a <;> fin_cases b <;> fin_cases j <;> fin_cases k <;>
      norm_num [partialTraceRight, mixture, labelled, signals, abWeight, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.real_smul,
        Matrix.diagonal_apply, conjTwo]
  refine ⟨hab, ?_, ?_⟩
  · change partialTraceLeft (partialTraceRight (mixture labelled)) = _
    rw [hab]
    ext b c
    fin_cases b <;> fin_cases c <;>
      norm_num [partialTraceLeft, Fin.sum_univ_two, Matrix.diagonal_apply, abWeight]
  · ext ⟨b, c⟩ ⟨j, k⟩
    change (∑ a : Bit, mixture labelled ((a, b), c) ((a, j), k)) = mixture signals (b, c) (j, k)
    fin_cases b <;> fin_cases c <;> fin_cases j <;> fin_cases k <;>
      norm_num [mixture, labelled, signals, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.conjTranspose_apply, Complex.real_smul]

/-- Small Gram matrices of the labelled and unlabelled signals. -/
theorem signal_grams :
    labelled.conjTranspose * labelled = diagonal (fun _ ↦ (5 : ℂ)) ∧
    signals.conjTranspose * signals = (fun i j ↦ if i = j then (5 : ℂ) else 4) := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, labelled, signals,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.diagonal_apply, conjTwo]

end Papers.arxiv_2611_30220.QuantumCounterexample
